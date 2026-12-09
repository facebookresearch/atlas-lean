/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.RandomSubset
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
import Mathlib.Tactic.NormNum

/-!
# Fair random subsets: independent fair coins on a finite set

The law `randomSubsetLaw p` of `MathlibExt.Probability.Combinatorics.RandomSubset` puts
independent Bernoulli coordinates on `α → Bool` for a finite type `α`. This file records that its
coordinates are independent with the prescribed marginals, and studies its fair case
`fairLaw α`, in which every coordinate is `true` with probability `1 / 2`. For a finite type
`α`, `fairLaw α` is a probability law and equals the uniform law `uniformOn Set.univ` on
`α → Bool`; it is not defined for infinite `α`.

## Main results

* `iIndepFun_randomSubsetLaw`, `randomSubsetLaw_real_eval_eq_true`: under `randomSubsetLaw p`
  the coordinates are independent and the coordinate `a` is `true` with probability `p a`.
* `fairLaw_eq_uniformOn`: the fair law is the uniform law on `α → Bool`.
* `iIndepFun_fairLaw`, `fairLaw_real_eval_eq_true`: the coordinates of the fair law are
  independent fair coins.
* `measureReal_ne_eq_half`: two independent Boolean random variables, the first of them fair,
  differ with probability `1 / 2`, whatever the law of the second.

## References

* Y. Zhao, *The Probabilistic Method in Combinatorics*, MIT 18.218 lecture notes, Spring 2019,
  Setup 7.10 (https://yufeizhao.com/pm/sp19/pmnotes.pdf).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal NNReal

namespace MathlibExt.Probability.Combinatorics.RandomSubset

variable {α : Type*}

/-- **The coordinates of a random subset are independent.** For a finite type `α` and
`p : α → [0, 1]`, the coordinate maps `ω ↦ ω a` on `α → Bool` are mutually independent under
`randomSubsetLaw p`. -/
theorem iIndepFun_randomSubsetLaw [Fintype α] (p : α → I) :
    iIndepFun (fun a (ω : α → Bool) => ω a) (randomSubsetLaw p) :=
  iIndepFun_pi (X := fun _ => id) fun _ => measurable_id.aemeasurable

/-- **Marginals of a random subset.** For a finite type `α`, `p : α → [0, 1]` and `a : α`, the
random subset with law `randomSubsetLaw p` contains `a`, that is, the coordinate `a` is `true`,
with probability `p a`. -/
theorem randomSubsetLaw_real_eval_eq_true [Fintype α] (p : α → I) (a : α) :
    (randomSubsetLaw p).real {ω | ω a = true} = p a := by
  have h := randomSubsetLaw_real_containsEvent p {a}
  rw [Finset.prod_singleton] at h
  rw [← h]
  congr 1
  ext ω
  simp [containsEvent]

/-- **The fair random subset.** For a finite type `α`, the law on `α → Bool` of independent fair
coins: `randomSubsetLaw` with every coordinate `true` with probability `1 / 2`. -/
noncomputable def fairLaw (α : Type*) [Fintype α] : Measure (α → Bool) :=
  randomSubsetLaw fun _ : α => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

/-- For a finite type `α`, the fair law on `α → Bool` is a probability measure. -/
instance [Fintype α] : IsProbabilityMeasure (fairLaw α) := by
  unfold fairLaw
  infer_instance

/-- **The fair random subset is uniform.** For a finite type `α`, the law `fairLaw α` of
independent fair coins on `α → Bool` equals the uniform law `uniformOn Set.univ` on the
`2 ^ |α|` assignments. -/
theorem fairLaw_eq_uniformOn [Fintype α] :
    fairLaw α = uniformOn (Set.univ : Set (α → Bool)) := by
  rw [fairLaw, randomSubsetLaw, ← Set.pi_univ, uniformOn_pi]
  congr 1
  funext _
  refine Measure.ext_of_singleton fun b => ?_
  rw [uniformOn_univ]
  cases b
  · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl]
    simp only [Measure.count_singleton, Fintype.card_bool, Nat.cast_ofNat, one_div]
    rw [show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by simp]
    congr 1
    ext
    simp [coe_symm_eq]
    norm_num
  · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
    simp only [Measure.count_singleton, Fintype.card_bool, Nat.cast_ofNat, one_div]
    rw [show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by simp]
    congr 1

/-- **The fair coins are independent.** For a finite type `α`, the coordinate maps
`ω ↦ ω a` on `α → Bool` are mutually independent under `fairLaw α`. -/
theorem iIndepFun_fairLaw [Fintype α] :
    iIndepFun (fun a (ω : α → Bool) => ω a) (fairLaw α) :=
  iIndepFun_randomSubsetLaw _

/-- **The fair coins are fair.** For a finite type `α` and `a : α`, the coordinate `a` is `true`
with probability `1 / 2` under `fairLaw α`. -/
theorem fairLaw_real_eval_eq_true [Fintype α] (a : α) :
    (fairLaw α).real {ω | ω a = true} = 1 / 2 :=
  randomSubsetLaw_real_eval_eq_true _ a

/-- **Two independent bits, one of them fair, differ with probability one half.** Let `P` be a
probability measure and `Y Z : Ω → Bool` independent measurable random variables with
`P(Y = true) = 1 / 2`. Then `P(Y ≠ Z) = 1 / 2`, whatever the law of `Z`. -/
theorem measureReal_ne_eq_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y Z : Ω → Bool} (hY : Measurable Y) (hZ : Measurable Z)
    (hind : IndepFun Y Z P) (hfair : P.real {ω | Y ω = true} = 1 / 2) :
    P.real {ω | Y ω ≠ Z ω} = 1 / 2 := by
  have hT : MeasurableSet {ω | Y ω = true} := hY (measurableSet_singleton true)
  have hZT : MeasurableSet {ω | Z ω = true} := hZ (measurableSet_singleton true)
  have hYF : P.real {ω | Y ω = false} = 1 / 2 := by
    have h := measureReal_compl (μ := P) hT
    rw [probReal_univ, hfair] at h
    have hc : {ω | Y ω = false} = {ω | Y ω = true}ᶜ := by
      ext ω
      simp
    rw [hc, h]
    norm_num
  have hZF : P.real {ω | Z ω = false} = 1 - P.real {ω | Z ω = true} := by
    rw [← probReal_univ (μ := P), ← measureReal_compl hZT]
    congr 1
    ext ω
    simp
  have hmul : ∀ b c : Bool,
      P.real ({ω | Y ω = b} ∩ {ω | Z ω = c}) = P.real {ω | Y ω = b} * P.real {ω | Z ω = c} :=
    fun b c => by
      simp only [measureReal_def]
      rw [← ENNReal.toReal_mul]
      exact congrArg ENNReal.toReal
        (hind.measure_inter_preimage_eq_mul {b} {c} (measurableSet_singleton b)
          (measurableSet_singleton c))
  have hsplit : {ω | Y ω ≠ Z ω} =
      ({ω | Y ω = true} ∩ {ω | Z ω = false}) ∪ ({ω | Y ω = false} ∩ {ω | Z ω = true}) := by
    ext ω
    cases hy : Y ω <;> cases hz : Z ω <;> simp [hy, hz]
  have hdisj : Disjoint ({ω | Y ω = true} ∩ {ω | Z ω = false})
      ({ω | Y ω = false} ∩ {ω | Z ω = true}) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    have ht : Y ω = true := h1.1
    have hf : Y ω = false := h2.1
    rw [ht] at hf
    exact Bool.noConfusion hf
  have hm2 : MeasurableSet ({ω | Y ω = false} ∩ {ω | Z ω = true}) :=
    (hY (measurableSet_singleton false)).inter hZT
  rw [hsplit, measureReal_union hdisj hm2, hmul, hmul, hfair, hYF, hZF]
  ring

end MathlibExt.Probability.Combinatorics.RandomSubset
