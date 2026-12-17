/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Logic.Equiv.Fin.Basic
public import MathlibExt.Probability.Statistics.MultipleTesting.BenjaminiHochberg

@[expose] public section

namespace WantedExt.Biology.VariantFamilyErrorRatesWanted

open MeasureTheory
open MathlibExt.Probability.Statistics.MultipleTesting

/-- For a set $H$ of pooled hypotheses, where the hypothesis of variant $i < M$ and trait $t < P$ is
the pooled index of the pair $(i, t)$ under Mathlib's bijection `finProdFinEquiv`, the slice of
family $i$ is the set of traits $t$ whose pair $(i, t)$ lies in $H$. -/
noncomputable def familySlice {M P : ℕ} (H : Finset (Fin (M * P))) (i : Fin M) :
    Finset (Fin P) :=
  Finset.univ.filter fun t => finProdFinEquiv (i, t) ∈ H

/-- A variant's global null is true precisely when every trait null in its family is true. -/
noncomputable def variantNulls {M P : ℕ} (H0 : Finset (Fin (M * P))) : Finset (Fin M) :=
  Finset.univ.filter fun i => familySlice H0 i = Finset.univ

/-- Expected pooled false-discovery proportion. `H0` contains the true trait nulls. -/
noncomputable def gFDR {M P : ℕ} (μ : Measure (Fin (M * P) → ℝ))
    (H0 : Finset (Fin (M * P)))
    (R : (Fin (M * P) → ℝ) → Finset (Fin (M * P))) : ℝ :=
  ∫ p, falseDiscoveryProportion H0 (R p) ∂μ

/-- Mean expected within-family false-discovery proportion over all `M` families. -/
noncomputable def aFDR {M P : ℕ} (μ : Measure (Fin (M * P) → ℝ))
    (H0 : Finset (Fin (M * P)))
    (R : (Fin (M * P) → ℝ) → Finset (Fin (M * P))) : ℝ :=
  (1 / (M : ℝ)) * ∑ i : Fin M,
    ∫ p, falseDiscoveryProportion (familySlice H0 i) (familySlice (R p) i) ∂μ

/-- Expected false-discovery proportion among rejected variant global nulls. -/
noncomputable def vFDR {M P : ℕ} (μ : Measure (Fin (M * P) → ℝ))
    (H0 : Finset (Fin (M * P)))
    (Rv : (Fin (M * P) → ℝ) → Finset (Fin M)) : ℝ :=
  ∫ p, falseDiscoveryProportion (variantNulls H0) (Rv p) ∂μ

/-- Expected within-family false-discovery proportion averaged over the selected families.
The selected-family count is data-dependent and remains inside the expectation. -/
noncomputable def sFDR {M P : ℕ} (μ : Measure (Fin (M * P) → ℝ))
    (H0 : Finset (Fin (M * P)))
    (R : (Fin (M * P) → ℝ) → Finset (Fin (M * P)))
    (S : (Fin (M * P) → ℝ) → Finset (Fin M)) : ℝ :=
  ∫ p, (1 / max ((S p).card : ℝ) 1) *
    ∑ i ∈ S p, falseDiscoveryProportion (familySlice H0 i) (familySlice (R p) i) ∂μ

/-- Probability of rejecting at least one true trait null. -/
noncomputable def gFWER {M P : ℕ} (μ : Measure (Fin (M * P) → ℝ))
    (H0 : Finset (Fin (M * P)))
    (R : (Fin (M * P) → ℝ) → Finset (Fin (M * P))) : ℝ :=
  μ.real {p | 0 < ((R p) ∩ H0).card}

/-- Probability of rejecting at least one true variant global null. -/
noncomputable def vFWER {M P : ℕ} (μ : Measure (Fin (M * P) → ℝ))
    (H0 : Finset (Fin (M * P)))
    (Rv : (Fin (M * P) → ℝ) → Finset (Fin M)) : ℝ :=
  μ.real {p | 0 < ((Rv p) ∩ variantNulls H0).card}

/-- Families containing at least one rejected trait hypothesis. -/
noncomputable def discoveredFamilies {M P : ℕ} (R : Finset (Fin (M * P))) :
    Finset (Fin M) :=
  Finset.univ.filter fun i => (familySlice R i).Nonempty

/-- The four error rates obtained from the counts and within-family proportions reported
in Table 1. There are five families of eight traits; ten rejections include two true nulls.
The discovered and selected families are the first three, and exactly one discovered variant
has a true global null. The within-family false-discovery proportions are `0`, `1`, `1/6`,
`0`, `0`. Constant decisions under a Dirac probability measure turn these realized proportions
into expected rates. Families and traits use zero-based indices.

This statement assumes the table's counts and proportions; it does not specify its individual
null classifications or starred rejection positions. Thus it records the numerical consequence
of the reported table data rather than an explicit transcription of the table.

For `1/5 ≤ q < 7/18`, gFDR is at most `q` while sFDR exceeds `q`. For
`7/30 ≤ q < 1/3`, aFDR is at most `q` while vFDR exceeds `q`.
The pooled and per-family BH guarantees under independent valid true-null p-values are
illustrations supplied by `integral_falseDiscoveryProportion_bhRejections_le_of_isValidPValue`;
the source's Figure 1 simulations are also illustrations, not assertions of this declaration.

Source: C. B. Peterson, M. Bogomolov, Y. Benjamini and C. Sabatti,
"Many phenotypes without many false discoveries: error controlling strategies for
multitrait association studies", Genetic Epidemiology 40 (2016), 45–56,
"Global Error Measures for Structured Hypotheses", Tables 1–2 and Figure 1,
https://doi.org/10.1002/gepi.21942, PMCID PMC4738479. -/
public theorem_wanted errorRates_of_table1_counts (p₀ : Fin (5 * 8) → ℝ)
    (H0 R₀ : Finset (Fin (5 * 8)))
    (hR : R₀.card = 10)
    (hV : (R₀ ∩ H0).card = 2)
    (hDiscovered : discoveredFamilies R₀ = ({0, 1, 2} : Finset (Fin 5)))
    (hVariant : (({0, 1, 2} : Finset (Fin 5)) ∩ variantNulls H0).card = 1)
    (hFamilyR : ∀ i : Fin 5, (familySlice R₀ i).card = ![3, 1, 6, 0, 0] i)
    (hFamilyV : ∀ i : Fin 5, ((familySlice R₀ i) ∩ (familySlice H0 i)).card =
      ![0, 1, 1, 0, 0] i) :
    gFDR (Measure.dirac p₀) H0 (fun _ => R₀) = 1 / 5 ∧
      vFDR (Measure.dirac p₀) H0 (fun _ => discoveredFamilies R₀) = 1 / 3 ∧
      aFDR (Measure.dirac p₀) H0 (fun _ => R₀) = 7 / 30 ∧
      sFDR (Measure.dirac p₀) H0 (fun _ => R₀)
        (fun _ => discoveredFamilies R₀) = 7 / 18

end WantedExt.Biology.VariantFamilyErrorRatesWanted
