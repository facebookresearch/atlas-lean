/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.RecursiveIndependence
import MathlibExt.Probability.Statistics.RecursiveIndependenceMeans
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Tests of conditional relevance on nonconstant binary observations -/

namespace MathlibExtTest.Probability.RecursiveIndependence

open MeasureTheory ProbabilityTheory MathlibExt.Probability.RecursiveIndependence
open scoped ENNReal

noncomputable section

private abbrev Ω := Fin 3 → Bool

-- Four equally weighted outcomes. Repeated configurations are allowed.
private noncomputable def four (a b c d : Ω) : Measure Ω :=
  (4 : ℝ≥0∞)⁻¹ • (Measure.dirac a + Measure.dirac b + Measure.dirac c + Measure.dirac d)

private theorem four_apply (a b c d : Ω) (s : Set Ω) [DecidablePred (· ∈ s)] :
    four a b c d s = (4 : ℝ≥0∞)⁻¹ * ((if a ∈ s then 1 else 0) +
      (if b ∈ s then 1 else 0) + (if c ∈ s then 1 else 0) + (if d ∈ s then 1 else 0)) := by
  simp [four, Measure.dirac_apply' _ (.of_discrete : MeasurableSet s),
    Set.indicator_apply, smul_eq_mul, mul_add, mul_ite]

private instance (a b c d : Ω) : IsProbabilityMeasure (four a b c d) := by
  constructor
  norm_num [four_apply]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private abbrev X (i : Fin 3) (w : Ω) := w i
private abbrev parity := four ![false, false, false] ![false, true, true]
  ![true, false, true] ![true, true, false]
private abbrev diag := four ![false, false, false] ![false, false, false]
  ![true, true, true] ![true, true, true]

private theorem diagonal_edge : MarginalEdge diag 0 1 := by
  classical
  refine ⟨by decide, ?_⟩
  simp only [BlockCI, ite_true]
  intro h
  have hi : IndepFun (X 0) (X 1) diag :=
    h.comp (measurable_pi_apply (⟨0, by simp⟩ : ({0} : Finset (Fin 3))))
      (measurable_pi_apply (⟨1, by simp⟩ : ({1} : Finset (Fin 3))))
  have he := hi.measure_inter_preimage_eq_mul {false} {false}
    (measurableSet_singleton _) (measurableSet_singleton _)
  have hn := congrArg ENNReal.toReal he
  norm_num [diag, four_apply, X, ENNReal.toReal_mul] at hn

example : Relevant diag 0 1 := diagonal_edge.relevant

-- The first two bits in the parity law have all four possible outcomes with equal mass.
private theorem parity_marginal : BlockCI parity {0} {1} ∅ := by
  classical
  have h : IndepFun (X 0) (X 1) parity := by
    apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro s t _ _
    by_cases hs₀ : false ∈ s <;> by_cases hs₁ : true ∈ s <;>
      by_cases ht₀ : false ∈ t <;> by_cases ht₁ : true ∈ t <;>
      norm_num [four_apply, X, Set.mem_inter_iff, hs₀, hs₁, ht₀, ht₁] <;>
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp <;>
      norm_num [ENNReal.toReal_mul]
  simp only [BlockCI, ite_true]
  have eq (i : Fin 3) : ({i} : Finset (Fin 3)).restrict (π := fun _ => Bool) =
      (fun b (_ : ({i} : Finset (Fin 3))) => b) ∘ X i := by
    funext w j
    simp [Finset.restrict, X, Finset.mem_singleton.mp j.property]
  rw [eq, eq]
  exact h.comp Measurable.of_discrete Measurable.of_discrete

example : ¬ MarginalEdge parity 0 1 := fun h => h.2 parity_marginal

-- Conditioning on parity makes the first bit known when the second bit is also observed.
private theorem parity_dependent_given_third : ¬ BlockCI parity {0} {1} {2} := by
  classical
  intro h
  simp only [BlockCI, Finset.singleton_ne_empty, ite_false] at h
  let Z := ({2} : Finset (Fin 3)).restrict (π := fun _ => Bool)
  let z : (i : ({2} : Finset (Fin 3))) → Bool := fun _ => false
  have hc : CondIndepFun (.comap Z inferInstance) (Finset.measurable_restrict _).comap_le
      (X 0) (X 1) parity :=
    h.comp (measurable_pi_apply (⟨0, by simp⟩ : ({0} : Finset (Fin 3))))
      (measurable_pi_apply (⟨1, by simp⟩ : ({1} : Finset (Fin 3))))
  have hZ : Measurable Z := Finset.measurable_restrict _
  have hY : Measurable (X 1) := measurable_pi_apply _
  have hX : Measurable (X 0) := measurable_pi_apply _
  let ZY := fun w => (Z w, X 1 w)
  have hZY : Measurable ZY := hZ.prodMk hY
  have zero_coord (w : Ω) : Z w = z ↔ w 2 = false := by
    constructor
    · intro hw; exact congrFun hw ⟨2, by simp⟩
    · intro hw; funext j
      change w j.val = false
      rwa [Finset.mem_singleton.mp j.property]
  have mz : parity.map Z {z} = (4 : ℝ≥0∞)⁻¹ * 2 := by
    rw [Measure.map_apply hZ (measurableSet_singleton _)]
    norm_num [four_apply, zero_coord]
  have mzy : parity.map ZY {(z, false)} = (4 : ℝ≥0∞)⁻¹ := by
    rw [Measure.map_apply hZY (measurableSet_singleton _)]
    norm_num [four_apply, ZY, Prod.ext_iff, zero_coord, X]
  have ha := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hX hY hZ).mp hc.symm
  have he := ae_iff_of_countable.mp ha (z, false) (by rw [mzy]; norm_num)
  have e := congrArg (fun m : Measure Bool => m {false}) he
  change condDistrib (X 0) ZY parity (z, false) {false} = condDistrib (X 0) Z parity z {false} at e
  rw [condDistrib_apply_of_ne_zero hZY hX _ (by rw [mzy]; norm_num),
    condDistrib_apply_of_ne_zero hZ hX _ (by rw [mz]; norm_num), mz, mzy,
    Measure.map_apply (hZY.prodMk hX) (.prod (.singleton _) (.singleton _)),
    Measure.map_apply (hZ.prodMk hX) (.prod (.singleton _) (.singleton _))] at e
  have hn := congrArg ENNReal.toReal e
  norm_num [four_apply, ZY, Prod.ext_iff, zero_coord, X, ENNReal.toReal_mul] at hn

example : Relevant parity 0 1 :=
  ⟨by decide, {2}, by decide, by decide, parity_dependent_given_third⟩

private theorem four_integral (a b c d : Ω) (f : Ω → ℝ) :
    ∫ x, f x ∂four a b c d = 4⁻¹ * (f a + f b + f c + f d) := by
  rw [four, integral_smul_measure, integral_add_measure .of_finite .of_finite,
    integral_add_measure .of_finite .of_finite, integral_add_measure .of_finite .of_finite]
  simp [smul_eq_mul]

-- Here the classes do have different means; invoke the public class-mean result itself.
example : ¬ IndepFun (fun w => if X 0 w then (1 : ℝ) else 0) (X 1) diag := by
  classical
  let f := fun w => if X 0 w then (1 : ℝ) else 0
  have mass (b : Bool) : diag.real (X 1 ⁻¹' {b}) = 1 / 2 := by
    cases b <;> norm_num [Measure.real, diag, four_apply, X, ENNReal.toReal_mul]
  apply not_indepFun_of_classMean_ne diag f (X 1) .of_finite (measurable_pi_apply _) (fun b => by
    rw [mass]; norm_num)
  rw [← integral_indicator (.of_discrete : MeasurableSet (X 1 ⁻¹' {true})),
    ← integral_indicator (.of_discrete : MeasurableSet (X 1 ⁻¹' {false})), mass, mass]
  norm_num [diag, four_integral, Set.indicator_apply, f, X]

-- In contrast, an observation with values ±1 in one class and ±2 in the other has
-- identical conditional means but is not independent of the label.
private def signedValue (w : Ω) : ℝ :=
  if X 0 w then (if X 1 w then 2 else -2) else (if X 1 w then 1 else -1)

example : ((∫ w in X 0 ⁻¹' {true}, signedValue w ∂parity) / parity.real (X 0 ⁻¹' {true}) =
      (∫ w in X 0 ⁻¹' {false}, signedValue w ∂parity) / parity.real (X 0 ⁻¹' {false})) ∧
    ¬ IndepFun signedValue (X 0) parity := by
  classical
  constructor
  · rw [← integral_indicator (.of_discrete : MeasurableSet (X 0 ⁻¹' {true})),
      ← integral_indicator (.of_discrete : MeasurableSet (X 0 ⁻¹' {false}))]
    norm_num [parity, four_integral, Set.indicator_apply, signedValue, X]
  · intro h
    have he := h.measure_inter_preimage_eq_mul {2} {true}
      (measurableSet_singleton _) (measurableSet_singleton _)
    have hn := congrArg ENNReal.toReal he
    norm_num [parity, four_apply, signedValue, X, ENNReal.toReal_mul] at hn

end

end MathlibExtTest.Probability.RecursiveIndependence
