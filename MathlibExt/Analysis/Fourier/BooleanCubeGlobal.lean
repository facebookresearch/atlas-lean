/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import MathlibExt.Probability.Configuration.CylinderDeriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Global functions on the p-biased cube

Let `0 < p < 1`. On `BoolCube n` we interpret `true` as `1` and `false` as `0` and use the
Bernoulli product law with probability `p` of `true`. Restrictions overwrite the fixed
coordinates; their expectation under the original product law is therefore the expectation
under the product law on the unfixed coordinates.

* `BooleanCube.IsMeasureGlobal`: a Boolean function's true-set probability grows by at most `δ`
  when up to `r` coordinates are fixed to `true`.
* `BooleanCube.IsRestrictionNormGlobal`: a real function's `L²` norm is at most `ε` after every
  assignment of values to at most `r` coordinates. For Boolean indicators and `ε ≥ 0` the norm
  bound is equivalent to a bound of `ε²` on all corresponding true-set probabilities.
* `BooleanCube.generalizedInfluence`: the mean square of the alternating difference over `S`.
  The normalized derivative multiplies that difference by `√(p(1-p))^|S|`. At `p = 1/2`, the
  singleton influence is four times `BooleanCube.boolInfluence` for the same real-valued score.

Both globalness conditions include the empty restriction. The definitions use the full open
interval for `p`, not the `p ≤ 1/2` regime in which the first reference studies measure globalness.

## References

* Peter Keevash, Noam Lifshitz, Eoin Long, and Dor Minzer, *Hypercontractivity for global functions
  and sharp thresholds*, Journal of the American Mathematical Society 37 (2024), 245–279,
  Definition 1.2 (p. 247), Section 2 and equation (2.2), and Definition 4.1 (p. 258).
* Yuval Filmus, Guy Kindler, Noam Lifshitz, and Dor Minzer, *Hypercontractivity on the symmetric
  group*, Forum of Mathematics, Sigma 12 (2024), e6, Definition 1.3 (p. 5), the symmetric-group
  analogue of the restriction-norm predicate below.
-/

public section

namespace BooleanCube

open MeasureTheory StatMech
open scoped BigOperators

variable {n : ℕ}

local notation "biasedLaw(" p ")" =>
  bernoulliProductMeasure (Subtype.mk (p : ℝ) (le_of_lt (And.left (Subtype.property p))) : NNReal)
    (le_of_lt (And.right (Subtype.property p)))

private theorem extendOff_empty (y : BoolCube n) (a : (∅ : Finset (Fin n)) → Bool) :
    extendOff ∅ y a = y := by
  funext j
  simp [extendOff_apply]

/-- **Measure globalness on the p-biased cube.** For `0 < p < 1`, a Boolean function `f` is
`(r, δ)`-measure-global if every set `J` of at most `r` coordinates, including `∅`, satisfies
`μ_p(f_{J → 1}) ≤ μ_p(f) + δ`. Here `μ_p` of a Boolean function is the probability it takes the
value `true`. In particular the empty restriction forces `δ ≥ 0`.

Source: Peter Keevash, Noam Lifshitz, Eoin Long, and Dor Minzer, *Hypercontractivity for global
functions and sharp thresholds*, Definition 4.1 (p. 258). -/
structure IsMeasureGlobal (p : Set.Ioo (0 : ℝ) 1) (r : ℕ) (δ : ℝ)
    (f : BoolCube n → Bool) : Prop where
  /-- **True-set probability bound.** Fixing at most `r` coordinates to `true` increases the
  true-set probability by at most `δ`. -/
  le_of_card_le : ∀ J : Finset (Fin n), J.card ≤ r →
    (∫ y : BoolCube n, (if f (extendOff J y (fun _ => true)) then (1 : ℝ) else 0)
      ∂biasedLaw(p)) ≤ (∫ y : BoolCube n, (if f y then (1 : ℝ) else 0) ∂biasedLaw(p)) + δ

/-- **Restriction-norm globalness on the p-biased cube.** For `0 < p < 1`, a real function is
`(r, ε)`-global if for every set `S` of at most `r` coordinates and every assignment `a` on `S`,
`√(E_p[(f_{S → a})²]) ≤ ε`. This includes `S = ∅`, so negative thresholds cannot work.

Source: the p-biased cube analogue of Yuval Filmus, Guy Kindler, Noam Lifshitz, and Dor Minzer,
*Hypercontractivity on the symmetric group*, Definition 1.3 (p. 5). -/
structure IsRestrictionNormGlobal (p : Set.Ioo (0 : ℝ) 1) (r : ℕ) (ε : ℝ)
    (f : BoolCube n → ℝ) : Prop where
  /-- **Bound on every restricted norm.** Every assignment to at most `r` coordinates yields a
  restricted function whose `L²` norm is at most `ε`. -/
  le_of_card_le : ∀ S : Finset (Fin n), S.card ≤ r → ∀ a : S → Bool,
    Real.sqrt (∫ y : BoolCube n, f (extendOff S y a) ^ 2 ∂biasedLaw(p)) ≤ ε

/-- **Squared restriction norm of an indicator.** On the p-biased cube with `0 < p < 1`, the
square of the `L²` norm of a restricted Boolean indicator equals the probability that the
restriction is true, since its only real values are `0` and `1`. -/
theorem sq_sqrt_integral_extendOff_indicator (p : Set.Ioo (0 : ℝ) 1) (f : BoolCube n → Bool)
    (S : Finset (Fin n)) (a : S → Bool) :
    Real.sqrt (∫ y : BoolCube n, (if f (extendOff S y a) then (1 : ℝ) else 0) ^ 2
      ∂biasedLaw(p)) ^ 2 =
        (∫ y : BoolCube n, (if f (extendOff S y a) then (1 : ℝ) else 0) ∂biasedLaw(p)) := by
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  split <;> norm_num

/-- **Restriction-norm globalness for indicators.** For `0 < p < 1` and `ε ≥ 0`, a Boolean
indicator is `(r, ε)`-restriction-norm-global exactly when every assignment to at most `r`
coordinates gives a restriction with true-set probability at most `ε²`. -/
theorem isRestrictionNormGlobal_indicator_iff (p : Set.Ioo (0 : ℝ) 1) (r : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) (f : BoolCube n → Bool) :
    IsRestrictionNormGlobal p r ε (fun y => if f y then (1 : ℝ) else 0) ↔
      ∀ S : Finset (Fin n), S.card ≤ r → ∀ a : S → Bool,
        (∫ y : BoolCube n, (if f (extendOff S y a) then (1 : ℝ) else 0) ∂biasedLaw(p)) ≤ ε ^ 2 := by
  constructor
  · intro h S hS a
    rw [← sq_sqrt_integral_extendOff_indicator p f S a]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (h.le_of_card_le S hS a) _
  · intro h
    refine ⟨fun S hS a => (Real.sqrt_le_iff).2 ⟨hε, ?_⟩⟩
    rw [← Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
      sq_sqrt_integral_extendOff_indicator]
    exact h S hS a

/-- **Alternating difference on the Boolean cube.** For a set `S` of coordinates, sum the
restrictions indexed by `T ⊆ S` (the coordinates assigned `true`), with sign `(-1)^(|S|-|T|)`.
This is the unnormalized difference of Keevash, Lifshitz, Long, and Minzer,
*Hypercontractivity for global functions and sharp thresholds*, Definition 1.2 (p. 247).
For `S = ∅` it gives `f`. -/
noncomputable def alternatingDifference (f : BoolCube n → ℝ) (S : Finset (Fin n))
    (y : BoolCube n) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * f (extendOff S y (fun i => decide (i.1 ∈ T)))

/-- **Empty alternating difference.** An alternating difference over no coordinates is the
original function. -/
@[simp] theorem alternatingDifference_empty (f : BoolCube n → ℝ) :
    alternatingDifference f ∅ = f := by
  funext y
  simp [alternatingDifference, extendOff_empty]

private theorem extendOff_insert_assignment {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S)
    (y : BoolCube n) (a : Fin n → Bool) :
    extendOff (insert i S) y (fun j => a j.1) =
      Function.update (extendOff S y (fun j => a j.1)) i (a i) := by
  funext j
  by_cases h : j = i <;> simp [extendOff_apply, h, hi]

private theorem alternatingDifference_insert (f : BoolCube n → ℝ) {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ S) (y : BoolCube n) :
    alternatingDifference f (insert i S) y =
      alternatingDifference (fun z => f (Function.update z i true)) S y -
        alternatingDifference (fun z => f (Function.update z i false)) S y := by
  simp only [alternatingDifference]
  rw [Finset.sum_powerset_insert hi, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTS := Finset.mem_powerset.mp hT
  have hiT := Finset.notMem_mono hTS hi
  have hcard := Finset.card_le_card hTS
  rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hiT]
  rw [show S.card + 1 - T.card = (S.card - T.card) + 1 by omega,
    Nat.add_sub_add_right, pow_succ]
  rw [extendOff_insert_assignment hi y (fun j => decide (j ∈ T)),
    extendOff_insert_assignment hi y (fun j => decide (j ∈ insert i T))]
  simp only [hiT, decide_false, Finset.mem_insert_self, decide_true]
  have ha : (fun j : S => decide (j.1 ∈ insert i T)) = fun j : S => decide (j.1 ∈ T) := by
    funext j
    have hji : j.1 ≠ i := fun h => hi (h ▸ j.2)
    simp [Finset.mem_insert, hji]
  rw [ha]
  ring

/-- **Singleton alternating difference.** In one coordinate `i` the alternating difference is
`f_{i → 1} - f_{i → 0}`. -/
theorem alternatingDifference_singleton (f : BoolCube n → ℝ) (i : Fin n) (y : BoolCube n) :
    alternatingDifference f {i} y =
      f (Function.update y i true) - f (Function.update y i false) := by
  simpa only [alternatingDifference_empty, insert_empty_eq] using
    alternatingDifference_insert f (S := ∅) (Finset.notMem_empty i) y

/-- **Normalized discrete derivative.** For `0 < p < 1`, the derivative `D_S f` is the
alternating difference multiplied by `√(p(1-p))^|S|`. For `S = ∅` the factor is `1` and the
function is unchanged. See Peter Keevash, Noam Lifshitz, Eoin Long, and Dor Minzer,
*Hypercontractivity for global functions and sharp thresholds*, Section 2 before (2.2). -/
noncomputable def biasedDerivative (p : Set.Ioo (0 : ℝ) 1) (f : BoolCube n → ℝ)
    (S : Finset (Fin n)) (y : BoolCube n) : ℝ :=
  Real.sqrt ((p : ℝ) * (1 - p)) ^ S.card * alternatingDifference f S y

/-- **Empty normalized derivative.** On the p-biased cube with `0 < p < 1`, the derivative
with respect to no coordinates is the original function. -/
@[simp] theorem biasedDerivative_empty (p : Set.Ioo (0 : ℝ) 1) (f : BoolCube n → ℝ) :
    biasedDerivative p f ∅ = f := by
  funext y
  simp [biasedDerivative]

/-- **Adjoining a coordinate to a normalized derivative.** For `0 < p < 1` and `i ∉ S`,
`D_{S ∪ {i}} f = √(p(1-p)) (D_S(f_{i → 1}) - D_S(f_{i → 0}))`, pointwise. Thus the derivative
applies the normalized single-coordinate differences successively, in any order. -/
theorem biasedDerivative_insert (p : Set.Ioo (0 : ℝ) 1) (f : BoolCube n → ℝ)
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (y : BoolCube n) :
    biasedDerivative p f (insert i S) y = Real.sqrt ((p : ℝ) * (1 - p)) *
      (biasedDerivative p (fun z => f (Function.update z i true)) S y -
        biasedDerivative p (fun z => f (Function.update z i false)) S y) := by
  simp only [biasedDerivative, alternatingDifference_insert _ hi, Finset.card_insert_of_notMem hi,
    pow_succ]
  ring

/-- **Generalized influence on the p-biased cube.** For `0 < p < 1`, the generalized
`S`-influence is `E_p[(Δ_S f)²]`, where `Δ_S` is the unnormalized alternating difference of
restrictions. Equivalently this is `E_p[(D_S f)²] / (p(1-p))^|S|`, with positive denominator.
For `S = ∅` it is `E_p[f²]`, not zero in general.

Source: Peter Keevash, Noam Lifshitz, Eoin Long, and Dor Minzer, *Hypercontractivity for global
functions and sharp thresholds*, Definition 1.2 (p. 247) and equation (2.2). -/
noncomputable def generalizedInfluence (p : Set.Ioo (0 : ℝ) 1) (f : BoolCube n → ℝ)
    (S : Finset (Fin n)) : ℝ :=
  ∫ y : BoolCube n, alternatingDifference f S y ^ 2 ∂biasedLaw(p)

/-- **Influence as a normalized derivative moment.** For `0 < p < 1`, dividing the mean square
of `D_S f` by the positive `(p(1-p))^|S|` gives the generalized `S`-influence. This is equation
(2.2) of Keevash, Lifshitz, Long, and Minzer, *Hypercontractivity for global functions and sharp
thresholds*. -/
theorem generalizedInfluence_eq_derivative (p : Set.Ioo (0 : ℝ) 1) (f : BoolCube n → ℝ)
    (S : Finset (Fin n)) : generalizedInfluence p f S =
      (∫ y : BoolCube n, biasedDerivative p f S y ^ 2 ∂biasedLaw(p)) /
        ((p : ℝ) * (1 - p)) ^ S.card := by
  have h : 0 < (p : ℝ) * (1 - p) := mul_pos p.property.1 (sub_pos.mpr p.property.2)
  have hpow : (Real.sqrt ((p : ℝ) * (1 - p)) ^ S.card) ^ 2 =
      ((p : ℝ) * (1 - p)) ^ S.card := by
    rw [← pow_mul, Nat.mul_comm S.card 2, pow_mul, Real.sq_sqrt h.le]
  apply (eq_div_iff (pow_ne_zero _ h.ne')).2
  rw [mul_comm]
  simp only [biasedDerivative, generalizedInfluence,
    mul_pow (Real.sqrt ((p : ℝ) * (1 - p)) ^ S.card), hpow, integral_const_mul]

/-- **Influence of the empty set.** On the p-biased cube for `0 < p < 1`, the empty-set influence
is the mean square of the original function. -/
@[simp] theorem generalizedInfluence_empty (p : Set.Ioo (0 : ℝ) 1) (f : BoolCube n → ℝ) :
    generalizedInfluence p f ∅ = ∫ y : BoolCube n, f y ^ 2 ∂biasedLaw(p) := by
  simp [generalizedInfluence]

/-- **Singleton influence on the p-biased cube.** For `0 < p < 1`, the influence of `{i}`
is the mean square of the difference between fixing coordinate `i` to `true` and to `false`. -/
theorem generalizedInfluence_singleton (p : Set.Ioo (0 : ℝ) 1) (f : BoolCube n → ℝ) (i : Fin n) :
    generalizedInfluence p f {i} = ∫ y : BoolCube n,
      (f (Function.update y i true) - f (Function.update y i false)) ^ 2 ∂biasedLaw(p) := by
  simp only [generalizedInfluence, alternatingDifference_singleton]

/-- **Influences of a coordinate indicator.** For `0 < p < 1` the singleton influence of
`j` on the `0/1` indicator of coordinate `i` is `1` when `i = j`, and `0` otherwise. -/
theorem generalizedInfluence_coordinate (p : Set.Ioo (0 : ℝ) 1) (i j : Fin n) :
    generalizedInfluence p (fun x => if x i then (1 : ℝ) else 0) {j} =
      if i = j then 1 else 0 := by
  let q : NNReal := ⟨p, p.property.1.le⟩
  have hq : q ≤ 1 := p.property.2.le
  rw [generalizedInfluence_singleton]
  change (∫ y : BoolCube n,
    ((if Function.update y j true i then (1 : ℝ) else 0) -
      (if Function.update y j false i then (1 : ℝ) else 0)) ^ 2 ∂bernoulliProductMeasure q hq) = _
  let _ : IsProbabilityMeasure (bernoulliProductMeasure (E := Fin n) q hq) := inferInstance
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

private theorem integral_biasedLaw_half (p : Set.Ioo (0 : ℝ) 1) (hp : (p : ℝ) = 1 / 2)
    (f : BoolCube n → ℝ) : (∫ y : BoolCube n, f y ∂biasedLaw(p)) = 𝔼 y, f y := by
  let q : NNReal := ⟨p, p.property.1.le⟩
  have hq : q ≤ 1 := p.property.2.le
  change (∫ y : BoolCube n, f y ∂bernoulliProductMeasure q hq) = _
  have hf : Integrable f (bernoulliProductMeasure q hq) := Integrable.of_finite
  rw [integral_fintype hf, expect_eq_sum_div_two_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h (b : Bool) : (bernoulliMeasure q hq).real {b} = 1 / 2 := by
    rw [bernoulliMeasure_real_singleton q hq b]
    change (if b then (p : ℝ) else 1 - p) = _
    cases b <;> norm_num [hp]
  rw [bernoulliProductMeasure.real_singleton (p := q) (hp := hq) y]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, one_pow,
    smul_eq_mul]
  rw [div_mul_eq_mul_div, one_mul]

/-- **Comparison with uniform coordinate influence.** If `p = 1/2`, the generalized influence
of `{i}` of any real-valued `f` is `4 * boolInfluence f i`. The same values of `f` are used on both
sides: the factor comes from the division by two in `boolInfluence` before squaring. -/
theorem generalizedInfluence_singleton_half (p : Set.Ioo (0 : ℝ) 1) (hp : (p : ℝ) = 1 / 2)
    (f : BoolCube n → ℝ) (i : Fin n) : generalizedInfluence p f {i} = 4 * boolInfluence f i := by
  have h : (𝔼 y, ((f y - f (flipCoord y i)) / 2) ^ 2) = boolInfluence f i := by
    rw [expect_sq_eq_sum_boolFourierCoeff_sq, boolInfluence_eq_sum_sq, Finset.sum_filter]
    simp only [boolFourierCoeff_derivative, ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [generalizedInfluence_singleton, integral_biasedLaw_half p hp, ← h, Finset.mul_expect]
  refine Finset.expect_congr rfl fun y _ => ?_
  have hy : Function.update y i (y i) = y := Function.update_eq_self i y
  have hf : flipCoord y i = Function.update y i (!y i) := by
    funext j
    by_cases hij : j = i
    · subst j
      simp
    · simp [flipCoord_apply_of_ne _ hij, Function.update_of_ne hij]
  cases hb : y i
  · rw [hb] at hy hf
    rw [hf, Bool.not_false, hy]
    ring
  · rw [hb] at hy hf
    rw [hf, Bool.not_true, hy]
    ring

end BooleanCube
