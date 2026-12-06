/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace WantedExt.Biology.AmbientBinomialTestWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval

/-- Empty barcodes have strictly fewer than fifty transcripts. -/
def emptyBarcodes {b g : ℕ} (C : Fin b → Fin g → ℕ) : Finset (Fin b) :=
  Finset.univ.filter fun barcode => (∑ gene, C barcode gene) < 50

/-- Gene counts pooled over all empty barcodes in one array. -/
def ambientCounts {b g : ℕ} (C : Fin b → Fin g → ℕ) (gene : Fin g) : ℕ :=
  ∑ barcode ∈ emptyBarcodes C, C barcode gene

/-- Gene proportions in the pooled empty-barcode transcripts. -/
noncomputable def ambientProfile {b g : ℕ} (C : Fin b → Fin g → ℕ)
    (gene : Fin g) : ℝ :=
  (ambientCounts C gene : ℝ) / ((∑ i, ambientCounts C i : ℕ) : ℝ)

/-- Append the ambient profile as the last program and normalize each by its L₁ norm. -/
noncomputable def normalizedPrograms {g k : ℕ} (G : Fin k → Fin g → ℝ)
    (P : Fin g → ℝ) (program : Fin (k + 1)) (gene : Fin g) : ℝ :=
  let H : Fin g → ℝ := Fin.snoc (α := fun _ => Fin g → ℝ) G P program
  H gene / ∑ i, |H i|

/-- Squared Euclidean residual of a nonnegative program fit to a cell's count vector. -/
noncomputable def squaredResidual {g k : ℕ} (X : Fin g → ℕ)
    (H : Fin (k + 1) → Fin g → ℝ) (U : Fin (k + 1) → ℝ) : ℝ :=
  ∑ gene, ((X gene : ℝ) - ∑ program, U program * H program gene) ^ 2

/-- Discrete inverse survival function: the least natural threshold whose strict upper tail
has probability at most `f`. For `0 < f < 1` the defining set is nonempty; no interpretation
outside that domain is asserted. -/
noncomputable def upperThreshold (N : ℕ) (q : unitInterval) (f : ℝ) : ℕ :=
  sInf {t : ℕ | (binomial N q).real (Set.Ioi t) ≤ f}

/-- For any cell in an array, pool barcodes with fewer than fifty transcripts to form the
ambient profile, append it to the nonnegative expression programs, and normalize all programs
to unit L₁ norm. A nonnegative least-squares minimizer `U` gives the ambient fraction `A` as
its last coefficient divided by its coefficient sum; `E` is the ambient viral share.

With the fitted inputs fixed, assume that the uninfected viral count has law
`Binomial(N, E * A)`. At a false-positive level `0 < f < 1`, call infection precisely when the
viral count strictly exceeds the discrete inverse-survival threshold. The null call probability
is at most `f`, and the threshold is the least natural count with this tail bound.

For an infected cell, put `Namb = ceil(N * A)`. Independent cellular and ambient viral counts
have laws `Binomial(N - Namb, pCell)` and `Binomial(Namb, E * A)`, respectively. Their sum has the
convolution law, whose strict tail at the same threshold is the sensitivity.

Finite barcode, gene and program sets, positive pooled transcript count, positive original
program L₁ norms, and a positive minimizing coefficient sum make the normalizations defined.
The profile's strict coordinate bounds are assumed as in the stated model. Probability
parameters lie in `[0,1]`; `Namb ≤ N` ensures that natural subtraction is the intended count.

Source: D. Kotliar, A. E. Lin, J. Logue et al., "Single-cell profiling of Ebola virus disease
in vivo reveals viral and host dynamics", Cell (2020), STAR Methods, "Detection of EBOV infected
cells" and "Estimation of the infection receiver operator characteristic",
https://doi.org/10.1016/j.cell.2020.10.002. -/
public theorem_wanted binomialTest_falsePositive_and_sensitivity
    (b g k : ℕ) (C : Fin b → Fin g → ℕ) (viral : Finset (Fin g))
    (hpool : 0 < ∑ gene, ambientCounts C gene)
    (hprofile : ∀ gene, 0 < ambientProfile C gene ∧ ambientProfile C gene < 1)
    (G : Fin k → Fin g → ℝ) (hG : ∀ program gene, 0 ≤ G program gene)
    (hGnorm : ∀ program, 0 < ∑ gene, |G program gene|)
    (X : Fin g → ℕ) (N : ℕ) (hN : N = ∑ gene, X gene)
    (U : Fin (k + 1) → ℝ) (hU : ∀ program, 0 ≤ U program)
    (hUsum : 0 < ∑ program, U program)
    (hfit : IsMinOn (squaredResidual X (normalizedPrograms G (ambientProfile C)))
      {V | ∀ program, 0 ≤ V program} U)
    (E A pCell : unitInterval)
    (hE : (E : ℝ) = ∑ gene ∈ viral, ambientProfile C gene)
    (hA : (A : ℝ) = U (Fin.last k) / ∑ program, U program)
    (f : ℝ) (hf₀ : 0 < f) (hf₁ : f < 1)
    (Ω₀ Ω₁ : Type*) [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (V : Ω₀ → ℕ) (hnull : HasLaw V (binomial N (E * A)) μ₀) :
    (∑ gene, ambientProfile C gene) = 1 ∧
    (∀ program, ∑ gene, |normalizedPrograms G (ambientProfile C) program gene| = 1) ∧
    normalizedPrograms G (ambientProfile C) (Fin.last k) = ambientProfile C ∧
    let T := upperThreshold N (E * A) f
    let Namb := Nat.ceil ((N : ℝ) * (A : ℝ))
    T ≤ N ∧
    (∀ t : ℕ, (binomial N (E * A)).real (Set.Ioi t) ≤ f ↔ T ≤ t) ∧
    μ₀.real {ω | T < V ω} ≤ f ∧
    Namb ≤ N ∧
    ∀ (B₁ B₂ : Ω₁ → ℕ)
      (hB₁ : HasLaw B₁ (binomial (N - Namb) pCell) μ₁)
      (hB₂ : HasLaw B₂ (binomial Namb (E * A)) μ₁)
      (hind : IndepFun B₁ B₂ μ₁),
      HasLaw (fun ω => B₁ ω + B₂ ω)
        (Measure.conv (binomial (N - Namb) pCell) (binomial Namb (E * A))) μ₁ ∧
      μ₁.real {ω | T < B₁ ω + B₂ ω} =
        (Measure.conv (binomial (N - Namb) pCell)
          (binomial Namb (E * A))).real (Set.Ioi T)

end WantedExt.Biology.AmbientBinomialTestWanted
