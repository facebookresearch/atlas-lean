/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.PolygenicTransmission

/-! # Mendelian expectation of an offspring polygenic score -/

@[expose] public section

namespace WantedExt.Biology.PolygenicTransmissionWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg (transmit)
open Domains.Biology.StatisticalGenetics.PolygenicTransmission

/-- At finitely many biallelic autosomal loci with real weights `β`, the score is the weighted
sum of allele counts `polygenicScore β`. The measurable parental genotypes `gm`, `gf` are
ordered pairs of Boolean alleles, and the child's genotype is `j ↦ (Tm ω j, Tf ω j)`.
Under Mendelian segregation conditional on both parental genotypes, the child's expected score
is `midParentScore β x y`, and its deviation from the mid-parent score has unconditional mean
zero. Neither expectation requires independent transmissions or any restriction on the
parental-genotype distribution. If all maternal and paternal transmissions are mutually
independent conditional on the parental genotypes, the deviation's conditional variance is
`(1/4) * ∑ j, β j ^ 2 * (Hᵐ j + Hᶠ j)`, where each `H` indicates parental allele count one.

Measurability is explicit. Since parental genotypes take finitely many values, conditioning
is expressed on each parental-genotype pair of nonzero probability. The measure `P` describes
the families studied and must satisfy the conditional Mendelian laws: selecting children on
a trait correlated with transmissions can invalidate those laws.

Source: D. J. Weiner, E. M. Wigdor, S. Ripke et al., "Polygenic transmission disequilibrium
confirms that common and rare variation act additively to create risk for autism spectrum
disorders", Nature Genetics 49 (2017), 978–985, https://doi.org/10.1038/ng.3863,
Supplementary Figure 1 and Online Methods "pTDT". The variance refinement follows from the
additional conditional independence assumption. The statement uses the model and proposition
of `Domains.Biology.StatisticalGenetics.PolygenicTransmission`.
-/
public theorem_wanted offspring_polygenicScore_mendelian_expectation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} (β : Fin M → ℝ) {gm gf : Ω → Fin M → Bool × Bool} {Tm Tf : Ω → Fin M → Bool}
    (hgm : Measurable gm) (hgf : Measurable gf) (hTm : Measurable Tm) (hTf : Measurable Tf)
    (hmendm : ∀ x y, P {ω | gm ω = x ∧ gf ω = y} ≠ 0 → ∀ j,
      HasLaw (fun ω => Tm ω j) (transmit (x j)).toMeasure (P[|{ω | gm ω = x ∧ gf ω = y}]))
    (hmendf : ∀ x y, P {ω | gm ω = x ∧ gf ω = y} ≠ 0 → ∀ j,
      HasLaw (fun ω => Tf ω j) (transmit (y j)).toMeasure (P[|{ω | gm ω = x ∧ gf ω = y}])) :
    (∀ x y, P {ω | gm ω = x ∧ gf ω = y} ≠ 0 →
      ∫ ω, polygenicScore β (fun j => (Tm ω j, Tf ω j)) ∂(P[|{ω | gm ω = x ∧ gf ω = y}]) =
        midParentScore β x y) ∧
    ∫ ω, (polygenicScore β (fun j => (Tm ω j, Tf ω j)) - midParentScore β (gm ω) (gf ω)) ∂P =
      0 ∧
    (∀ x y, P {ω | gm ω = x ∧ gf ω = y} ≠ 0 →
      iIndepFun (fun (k : Fin M ⊕ Fin M) ω => Sum.elim (Tm ω) (Tf ω) k)
        (P[|{ω | gm ω = x ∧ gf ω = y}]) →
      Var[fun ω => polygenicScore β (fun j => (Tm ω j, Tf ω j)) -
          midParentScore β (gm ω) (gf ω); P[|{ω | gm ω = x ∧ gf ω = y}]] =
        1 / 4 * ∑ j, β j ^ 2 * ((if alleleCount (x j) = 1 then 1 else 0) +
          (if alleleCount (y j) = 1 then 1 else 0)))

end WantedExt.Biology.PolygenicTransmissionWanted
