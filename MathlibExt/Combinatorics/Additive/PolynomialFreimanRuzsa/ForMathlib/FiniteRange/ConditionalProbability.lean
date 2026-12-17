/-
Copyright: neither this file nor the license of its source project names a copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: the contributors to the PFR project (https://github.com/teorth/pfr).
-/

/-
Source port of `PFR/ForMathlib/FiniteRange/ConditionalProbability.lean` from the PFR project
(https://github.com/teorth/pfr), commit 54dc86a9c2eb28daf5b9f7593205cdc12345f27c.
Modifications: change import paths, from `PFR.` to
`MathlibExt.Combinatorics.Additive.PolynomialFreimanRuzsa.`.
-/

module

public import Mathlib.Probability.ConditionalProbability
public import MathlibExt.Combinatorics.Additive.PolynomialFreimanRuzsa.ForMathlib.FiniteRange.Defs

public section

open MeasureTheory Set

namespace ProbabilityTheory
variable {Ω α : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω)
 [MeasurableSpace α] [MeasurableSingletonClass α]

-- TODO: Replace `sum_meas_smul_cond_fiber` once `FiniteRange` is in Mathlib.
/-- The **law of total probability** for a random variable taking finitely many values: a measure
`μ` can be expressed as a linear combination of its conditional measures `μ[|X ← x]` on fibers of a
random variable `X` valued in a fintype. -/
lemma sum_meas_smul_cond_fiber' {X : Ω → α} (hX : Measurable X) [finX : FiniteRange X]
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∑ x ∈ finX.toFinset, μ (X ⁻¹' {x}) • μ[|X ← x] = μ := by
  ext E hE
  calc
    _ = ∑ x ∈ finX.toFinset, μ (X ⁻¹' {x} ∩ E) := by
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_comm (μ _), cond_mul_eq_inter (hX (.singleton _))]
    _ = _ := by
      have : ⋃ x ∈ finX.toFinset, X ⁻¹' {x} ∩ E = E := by ext _; simp
      rw [← measure_biUnion_finset _ fun _ _ ↦ (hX (.singleton _)).inter hE, this]
      aesop (add simp [PairwiseDisjoint, Set.Pairwise, Function.onFun, disjoint_left])

end ProbabilityTheory
