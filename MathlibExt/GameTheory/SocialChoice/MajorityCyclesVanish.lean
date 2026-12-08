/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Defs.Unbundled
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Majority cycles vanish in large electorates unless the culture is indifferent

Let `p` be a probability distribution on the strict weak orders over three candidates
`C = {a, b, c}`, and write `p_xy` for the probability that an order drawn from `p` ranks `x`
strictly above `y`. Draw `n` orders independently from `p`, let `N_xy` be the number of drawn
orders ranking `x` above `y`, and let `c_n` be the probability that the sample's strict majority
relation is a cycle, `N_ab > N_ba`, `N_bc > N_cb` and `N_ca > N_ac`, or the three reversed
inequalities. Tsetlin, Regenwetter and Grofman show that when the population's weak majority
relation is transitive, `c_n` can stay away from `0` only if every pair of candidates is tied in
the population: if `p_xy ≠ p_yx` for some pair, then `c_n → 0`.

## Main definitions

* `StrictWeakOrder C`: the strict weak orders on a type `C`, as `Bool`-valued relations.
* `prefProb p x y`: the probability `p_xy`.
* `prefCount v x y`: the number `N_xy` of orders of the profile `v` ranking `x` above `y`.
* `HasMajorityCycle v`: the strict majority relation of the profile `v` is a cycle.
* `cycleProb p n`: the probability `c_n` of a majority cycle among `n` independent draws.

## Main results

* `cycleProb_tendsto_zero`: if the weak majority relation of `p` is transitive and
  `p_xy ≠ p_yx` for some pair `x ≠ y`, then `c_n → 0` (Theorem 1 of the source).

## Implementation notes

The candidates are `Fin 3`, with `a = 0`, `b = 1` and `c = 2`. A probability distribution on the
finitely many strict weak orders is given by its values `p B ≥ 0`, which sum to `1`, and `c_n` is
the exact finite sum, over the profiles `v : Fin n → StrictWeakOrder (Fin 3)`, of the product
weights `∏_k p (v k)` of the profiles with a majority cycle.

Transitivity of the population's weak majority, together with a pair that is not tied, leaves in
each of the two cyclic directions a pair that the population orders strictly against that
direction (`exists_neg_and_exists_pos`). A cycle in that direction needs the sample to reverse
that pair, and Chebyshev's inequality bounds the probability of such a reversal by `1 / (n μ²)`,
where `μ ≠ 0` is the population's margin on the pair (`sum_ite_nonneg_le`). So
`c_n ≤ 1 / (n μ₁²) + 1 / (n μ₂²)` for `n ≥ 1` (`exists_cycleProb_le`). The source's proof uses
the law of large numbers at this step; Chebyshev's inequality is proved here from the second
moment of the sum, as a finite sum over the profiles.

Public helpers: `isStrictWeakOrder_iff`, which makes `IsStrictWeakOrder` decidable on a finite
type; `sum_ite_nonneg_le` (Chebyshev's inequality for independent draws);
`exists_neg_and_exists_pos` (the pairs against each cyclic direction); and `exists_cycleProb_le`.

## References

* I. Tsetlin, M. Regenwetter and B. Grofman, "The impartial culture maximizes the probability of
  majority cycles", Social Choice and Welfare 21 (2003) 387–398, Section 3, Theorem 1 and the
  Appendix.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.MajorityCyclesVanish

open Finset Filter Topology

/-! ### Strict weak orders -/

/-- **Strict weak orders.** For a type `C`, a strict weak order on `C` is a relation `r` on `C`,
given as a `Bool`-valued function, that is a strict weak order in the sense of
`IsStrictWeakOrder`: irreflexive and transitive, with transitive incomparability (if neither of
`x, y` is above the other, and neither of `y, z`, then neither of `x, z`). For an order `B`,
`B.1 x y` says that `B` ranks `x` strictly above `y`.

Source: introduced here, for any type `C`, after I. Tsetlin, M. Regenwetter and B. Grofman, "The
impartial culture maximizes the probability of majority cycles", Soc. Choice Welf. 21 (2003)
387–398 (the version read: the published version on B. Grofman's UC Irvine page), Section 3,
which is stated there for a finite set `C` of candidates. -/
abbrev StrictWeakOrder (C : Type*) : Type _ :=
  {r : C → C → Bool // IsStrictWeakOrder C fun x y => r x y}

-- `IsStrictWeakOrder` of a `Bool`-valued relation on a finite type, as a decidable condition.
theorem isStrictWeakOrder_iff {C : Type*} (r : C → C → Bool) :
    IsStrictWeakOrder C (fun x y => r x y) ↔
      (∀ x, ¬ r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧
        ∀ x y z, ¬ r x y ∧ ¬ r y x → ¬ r y z ∧ ¬ r z y → ¬ r x z ∧ ¬ r z x :=
  ⟨fun h => ⟨h.irrefl, fun _ _ _ => h.trans _ _ _, h.incomp_trans⟩,
    fun ⟨h₁, h₂, h₃⟩ => { irrefl := h₁, trans := h₂, incomp_trans := h₃ }⟩

instance {C : Type*} [Fintype C] [DecidableEq C] :
    DecidablePred fun r : C → C → Bool => IsStrictWeakOrder C fun x y => r x y :=
  fun r => decidable_of_iff _ (isStrictWeakOrder_iff r).symm

/-! ### The probability model -/

/-- **Probability of a strict preference.** Let `C = {a, b, c}` be `Fin 3`, with `a = 0`, `b = 1`
and `c = 2`, and let `p` be a real function on the strict weak orders over `C`. For candidates
`x` and `y`, `p_xy = prefProb p x y` is the sum of `p B` over the orders `B` that rank `x`
strictly above `y` (`B.1 x y`). When `p` is a probability distribution, given by its values
`p B ≥ 0`, which sum to `1`, `p_xy` is the probability that an order drawn from `p` ranks `x`
strictly above `y`.

Source: introduced here, for any real function on the strict weak orders, after I. Tsetlin,
M. Regenwetter and B. Grofman, "The impartial culture maximizes the probability of majority
cycles", Soc. Choice Welf. 21 (2003) 387–398 (the version read: the published version on
B. Grofman's UC Irvine page), Section 3, which is stated there for a probability distribution. -/
noncomputable def prefProb (p : StrictWeakOrder (Fin 3) → ℝ) (x y : Fin 3) : ℝ :=
  ∑ B, if B.1 x y then p B else 0

/-- **Sample counts.** For a profile `v : Fin n → StrictWeakOrder (Fin 3)` of `n` orders over the
candidates `C = {a, b, c}` (`Fin 3`) and candidates `x` and `y`, `N_xy = prefCount v x y` is the
number of orders of the profile ranking `x` strictly above `y`.

Source: I. Tsetlin, M. Regenwetter and B. Grofman, "The impartial culture maximizes the
probability of majority cycles", Soc. Choice Welf. 21 (2003) 387–398 (the version read: the
published version on B. Grofman's UC Irvine page), Section 3. -/
def prefCount {n : ℕ} (v : Fin n → StrictWeakOrder (Fin 3)) (x y : Fin 3) : ℕ :=
  #{k | (v k).1 x y}

/-- **Majority cycle.** The strict majority relation of a profile `v` of `n` strict weak orders over
`C = {a, b, c}` (`Fin 3`, with `a = 0`, `b = 1`, `c = 2`) is a cycle if `N_ab > N_ba`,
`N_bc > N_cb` and `N_ca > N_ac`, or `N_ab < N_ba`, `N_bc < N_cb` and `N_ca < N_ac`, where `N_xy`
is the number of orders of `v` ranking `x` strictly above `y`.

Source: I. Tsetlin, M. Regenwetter and B. Grofman, "The impartial culture maximizes the
probability of majority cycles", Soc. Choice Welf. 21 (2003) 387–398 (the version read: the
published version on B. Grofman's UC Irvine page), Section 3, the definition of `P_c(p)`. -/
def HasMajorityCycle {n : ℕ} (v : Fin n → StrictWeakOrder (Fin 3)) : Prop :=
  (prefCount v 1 0 < prefCount v 0 1 ∧ prefCount v 2 1 < prefCount v 1 2 ∧
      prefCount v 0 2 < prefCount v 2 0) ∨
    (prefCount v 0 1 < prefCount v 1 0 ∧ prefCount v 1 2 < prefCount v 2 1 ∧
      prefCount v 2 0 < prefCount v 0 2)

instance {n : ℕ} : DecidablePred (HasMajorityCycle (n := n)) :=
  fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- **Probability of a majority cycle.** Let `p` be a real function on the strict weak orders over
`C = {a, b, c}` (`Fin 3`). For `n : ℕ`, `c_n = cycleProb p n` is the sum of the product weights
`∏_k p (v k)` over the profiles `v : Fin n → StrictWeakOrder (Fin 3)` whose strict majority
relation is a cycle (`HasMajorityCycle`). When `p` is a probability distribution, given by its
values `p B ≥ 0`, which sum to `1`, `c_n` is the probability that the strict majority relation of
`n` orders drawn independently from `p` is a cycle.

Source: introduced here, for any real function on the strict weak orders, after I. Tsetlin,
M. Regenwetter and B. Grofman, "The impartial culture maximizes the probability of majority
cycles", Soc. Choice Welf. 21 (2003) 387–398 (the version read: the published version on
B. Grofman's UC Irvine page), Section 3, the probability whose limit is `P_c(p)`, which is stated
there for a probability distribution. -/
noncomputable def cycleProb (p : StrictWeakOrder (Fin 3) → ℝ) (n : ℕ) : ℝ :=
  ∑ v : Fin n → StrictWeakOrder (Fin 3), if HasMajorityCycle v then ∏ k, p (v k) else 0

/-! ### Chebyshev's inequality for independent draws -/

section Chebyshev

variable {α : Type*} [Fintype α]

-- The sum, over all profiles, of a product of functions of the coordinates.
private theorem sum_prod_mul (p : α → ℝ) {n : ℕ} (e : Fin n → α → ℝ) :
    ∑ v : Fin n → α, (∏ k, p (v k)) * ∏ k, e k (v k) = ∏ k, ∑ a, p a * e k a := by
  rw [Fintype.prod_sum (fun k a => p a * e k a)]
  exact sum_congr rfl fun v _ => (prod_mul_distrib).symm

-- The product weights of a distribution `p` sum to `1`.
private theorem sum_prod_eq_one {p : α → ℝ} (hp1 : ∑ a, p a = 1) (n : ℕ) :
    ∑ v : Fin n → α, ∏ k, p (v k) = 1 := by
  have h := sum_prod_mul p (n := n) fun _ _ => 1
  simp only [prod_const_one, mul_one] at h
  rw [h, hp1, prod_const_one]

-- The mean of one coordinate under the product weights.
private theorem sum_prod_mul_apply (p : α → ℝ) (hp1 : ∑ a, p a = 1) (g : α → ℝ) {n : ℕ}
    (j : Fin n) : ∑ v : Fin n → α, (∏ k, p (v k)) * g (v j) = ∑ a, p a * g a := by
  have h := sum_prod_mul p fun k a => if k = j then g a else 1
  simp only [prod_ite_eq', mem_univ, ite_true] at h
  rw [h]
  have : ∀ k, ∑ a, p a * (if k = j then g a else 1) = if k = j then ∑ a, p a * g a else 1 := by
    intro k
    split_ifs <;> simp [hp1]
  simp only [this, prod_ite_eq', mem_univ, ite_true]

-- The mean of a product of two distinct coordinates under the product weights.
private theorem sum_prod_mul_apply_mul_apply (p : α → ℝ) (hp1 : ∑ a, p a = 1) (g : α → ℝ)
    {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∑ v : Fin n → α, (∏ k, p (v k)) * (g (v i) * g (v j)) = (∑ a, p a * g a) ^ 2 := by
  have h := sum_prod_mul p fun k a => (if k = i then g a else 1) * (if k = j then g a else 1)
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ite_true] at h
  rw [h]
  have : ∀ k, ∑ a, p a * ((if k = i then g a else 1) * (if k = j then g a else 1)) =
      (if k = i then ∑ a, p a * g a else 1) * (if k = j then ∑ a, p a * g a else 1) := by
    intro k
    by_cases hki : k = i
    · subst hki
      simp [hij]
    · by_cases hkj : k = j
      · subst hkj
        simp [hki]
      · simp [hki, hkj, hp1]
  simp only [this, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
  ring

-- The second moment of a centred sum of independent coordinates.
private theorem sum_prod_mul_sum_sq (p : α → ℝ) (hp1 : ∑ a, p a = 1) (g : α → ℝ)
    (hg : ∑ a, p a * g a = 0) (n : ℕ) :
    ∑ v : Fin n → α, (∏ k, p (v k)) * (∑ k, g (v k)) ^ 2 = n * ∑ a, p a * g a ^ 2 := by
  have h1 : ∀ v : Fin n → α, (∏ k, p (v k)) * (∑ k, g (v k)) ^ 2 =
      ∑ i, ∑ j, (∏ k, p (v k)) * (g (v i) * g (v j)) := by
    intro v
    rw [sq, sum_mul_sum, mul_sum]
    simp only [mul_sum]
  have h2 : ∀ i : Fin n,
      ∑ j, ∑ v : Fin n → α, (∏ k, p (v k)) * (g (v i) * g (v j)) = ∑ a, p a * g a ^ 2 := by
    intro i
    have hz : ∑ j ∈ univ.erase i, ∑ v : Fin n → α, (∏ k, p (v k)) * (g (v i) * g (v j)) = 0 :=
      sum_eq_zero fun j hj => by
        rw [sum_prod_mul_apply_mul_apply p hp1 g (ne_of_mem_erase hj).symm, hg]
        ring
    rw [← add_sum_erase univ (fun j => ∑ v : Fin n → α, (∏ k, p (v k)) * (g (v i) * g (v j)))
      (mem_univ i), hz, add_zero]
    have := sum_prod_mul_apply p hp1 (fun a => g a ^ 2) i
    simp only [sq] at this ⊢
    exact this
  simp only [h1]
  calc ∑ v : Fin n → α, ∑ i, ∑ j, (∏ k, p (v k)) * (g (v i) * g (v j))
      = ∑ i, ∑ j, ∑ v : Fin n → α, (∏ k, p (v k)) * (g (v i) * g (v j)) := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_comm
    _ = ∑ _i : Fin n, ∑ a, p a * g a ^ 2 := sum_congr rfl fun i _ => h2 i
    _ = n * ∑ a, p a * g a ^ 2 := by simp

-- Chebyshev's inequality: for `n ≥ 1` independent draws from `p` and a function `f` with
-- `|f| ≤ 1` and negative mean `μ`, the sum of the `f (v k)` is nonnegative with probability at
-- most `1 / (n μ²)`.
theorem sum_ite_nonneg_le {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) {f : α → ℝ}
    (hf : ∀ a, f a ^ 2 ≤ 1) (hμ : ∑ a, p a * f a < 0) {n : ℕ} (hn : 0 < n) :
    ∑ v : Fin n → α, (if 0 ≤ ∑ k, f (v k) then ∏ k, p (v k) else 0) ≤
      1 / (n * (∑ a, p a * f a) ^ 2) := by
  obtain ⟨μ, hμeq⟩ : ∃ μ, ∑ a, p a * f a = μ := ⟨_, rfl⟩
  rw [hμeq] at hμ ⊢
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : ∀ v : Fin n → α, 0 ≤ ∏ k, p (v k) := fun v => prod_nonneg fun k _ => hp0 _
  -- The centred function, its mean and its second moment.
  have hg : ∑ a, p a * (f a - μ) = 0 := by
    have e : ∀ a, p a * (f a - μ) = p a * f a - μ * p a := fun a => by ring
    simp only [e, sum_sub_distrib, ← mul_sum, hp1, hμeq, mul_one, sub_self]
  have hg2 : ∑ a, p a * (f a - μ) ^ 2 ≤ 1 := by
    have e : ∀ a, p a * (f a - μ) ^ 2 = p a * f a ^ 2 - 2 * μ * (p a * f a) + μ ^ 2 * p a :=
      fun a => by ring
    have h1 : ∑ a, p a * f a ^ 2 ≤ 1 :=
      (sum_le_sum fun a _ => mul_le_of_le_one_right (hp0 a) (hf a)).trans_eq hp1
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp1, hμeq, mul_one]
    nlinarith [sq_nonneg μ]
  have hsum : ∀ v : Fin n → α, ∑ k, (f (v k) - μ) = ∑ k, f (v k) - n * μ := by
    intro v
    simp [sum_sub_distrib]
  -- On the event, the centred sum is at least `n |μ|`.
  have hpt : ∀ v : Fin n → α,
      (if 0 ≤ ∑ k, f (v k) then ∏ k, p (v k) else 0) * (n * μ) ^ 2 ≤
        (∏ k, p (v k)) * (∑ k, (f (v k) - μ)) ^ 2 := by
    intro v
    split_ifs with h
    · rw [hsum v]
      refine mul_le_mul_of_nonneg_left ?_ (hw v)
      have : n * μ < 0 := mul_neg_of_pos_of_neg hn' hμ
      nlinarith
    · rw [zero_mul]
      exact mul_nonneg (hw v) (sq_nonneg _)
  have hmain := sum_le_sum fun v (_ : v ∈ univ) => hpt v
  rw [← sum_mul, sum_prod_mul_sum_sq p hp1 (fun a => f a - μ) hg n] at hmain
  have hle : (∑ v : Fin n → α, if 0 ≤ ∑ k, f (v k) then ∏ k, p (v k) else 0) *
      (n * (n * μ ^ 2)) ≤ n := by
    have e : (n : ℝ) * (n * μ ^ 2) = (n * μ) ^ 2 := by ring
    rw [e]
    exact hmain.trans (mul_le_of_le_one_right hn'.le hg2)
  have hμ2 : 0 < n * μ ^ 2 := mul_pos hn' (by nlinarith)
  rw [le_div_iff₀ hμ2]
  nlinarith

end Chebyshev

/-! ### Majority cycles -/

-- The margin `N_xy - N_yx` is a sum over the drawn orders.
private theorem prefCount_sub_prefCount {n : ℕ} (v : Fin n → StrictWeakOrder (Fin 3))
    (x y : Fin 3) :
    (prefCount v x y : ℝ) - prefCount v y x =
      ∑ k, ((if (v k).1 x y then 1 else 0) - (if (v k).1 y x then 1 else 0)) := by
  simp only [prefCount, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    sum_sub_distrib]

-- The population margin `p_xy - p_yx` is the mean of the indicator difference.
private theorem prefProb_sub_prefProb (p : StrictWeakOrder (Fin 3) → ℝ) (x y : Fin 3) :
    ∑ B, p B * ((if B.1 x y then 1 else 0) - (if B.1 y x then 1 else 0)) =
      prefProb p x y - prefProb p y x := by
  simp only [prefProb, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib]

-- The indicator difference is `-1`, `0` or `1`.
private theorem indicator_sub_sq_le (B : StrictWeakOrder (Fin 3)) (x y : Fin 3) :
    ((if B.1 x y then (1 : ℝ) else 0) - (if B.1 y x then 1 else 0)) ^ 2 ≤ 1 := by
  split_ifs <;> norm_num

-- If the population ranks `y` strictly above `x`, then with `n ≥ 1` independent draws, any event
-- that forces `N_xy > N_yx` has probability at most `(1 / (p_xy - p_yx)²) / n`.
private theorem sum_ite_le_div {p : StrictWeakOrder (Fin 3) → ℝ} (hp0 : ∀ B, 0 ≤ p B)
    (hp1 : ∑ B, p B = 1) {x y : Fin 3} (hxy : prefProb p x y < prefProb p y x) {n : ℕ}
    (hn : 0 < n) (P : (Fin n → StrictWeakOrder (Fin 3)) → Prop) [DecidablePred P]
    (hP : ∀ v, P v → prefCount v y x < prefCount v x y) :
    ∑ v : Fin n → StrictWeakOrder (Fin 3), (if P v then ∏ k, p (v k) else 0) ≤
      (1 / (prefProb p x y - prefProb p y x) ^ 2) / n := by
  have h := sum_ite_nonneg_le hp0 hp1 (f := fun B =>
      (if B.1 x y then (1 : ℝ) else 0) - (if B.1 y x then 1 else 0))
    (fun B => indicator_sub_sq_le B x y)
    (by rw [prefProb_sub_prefProb]; linarith) hn
  rw [prefProb_sub_prefProb] at h
  have e : 1 / (prefProb p x y - prefProb p y x) ^ 2 / (n : ℝ) =
      1 / (n * (prefProb p x y - prefProb p y x) ^ 2) := by
    rw [div_div, mul_comm]
  rw [e]
  refine le_trans (sum_le_sum fun v _ => ?_) h
  by_cases hv : P v
  · have key : 0 ≤ ∑ k, ((if (v k).1 x y then (1 : ℝ) else 0) -
        (if (v k).1 y x then 1 else 0)) := by
      rw [← prefCount_sub_prefCount, sub_nonneg, Nat.cast_le]
      exact (hP v hv).le
    simp only [hv, key, ite_true]
    exact le_rfl
  · simp only [hv, ite_false]
    split_ifs
    · exact prod_nonneg fun k _ => hp0 _
    · exact le_rfl

-- Transitivity of the weak majority, with a pair that is not tied, leaves in each cyclic direction
-- a pair that the population orders strictly against it.
theorem exists_neg_and_exists_pos {p : StrictWeakOrder (Fin 3) → ℝ}
    (htrans : ∀ x y z : Fin 3, x ≠ y → y ≠ z → x ≠ z → prefProb p y x ≤ prefProb p x y →
      prefProb p z y ≤ prefProb p y z → prefProb p z x ≤ prefProb p x z)
    (hne : ∃ x y : Fin 3, x ≠ y ∧ prefProb p x y ≠ prefProb p y x) :
    (prefProb p 0 1 < prefProb p 1 0 ∨ prefProb p 1 2 < prefProb p 2 1 ∨
        prefProb p 2 0 < prefProb p 0 2) ∧
      (prefProb p 1 0 < prefProb p 0 1 ∨ prefProb p 2 1 < prefProb p 1 2 ∨
        prefProb p 0 2 < prefProb p 2 0) := by
  have h012 := htrans 0 1 2 (by decide) (by decide) (by decide)
  have h120 := htrans 1 2 0 (by decide) (by decide) (by decide)
  have h201 := htrans 2 0 1 (by decide) (by decide) (by decide)
  have h021 := htrans 0 2 1 (by decide) (by decide) (by decide)
  have h102 := htrans 1 0 2 (by decide) (by decide) (by decide)
  have h210 := htrans 2 1 0 (by decide) (by decide) (by decide)
  obtain ⟨x, y, hxy, hne⟩ := hne
  have hne' : prefProb p 0 1 ≠ prefProb p 1 0 ∨ prefProb p 1 2 ≠ prefProb p 2 1 ∨
      prefProb p 2 0 ≠ prefProb p 0 2 := by
    fin_cases x <;> fin_cases y <;>
      first
      | exact absurd rfl hxy
      | exact Or.inl hne
      | exact Or.inl (Ne.symm hne)
      | exact Or.inr (Or.inl hne)
      | exact Or.inr (Or.inl (Ne.symm hne))
      | exact Or.inr (Or.inr hne)
      | exact Or.inr (Or.inr (Ne.symm hne))
  constructor
  · by_contra h
    simp only [not_or, not_lt] at h
    obtain ⟨h1, h2, h3⟩ := h
    have e3 := h012 h1 h2
    have e1 := h120 h2 h3
    have e2 := h201 h3 h1
    rcases hne' with hne' | hne' | hne' <;> apply hne' <;> linarith
  · by_contra h
    simp only [not_or, not_lt] at h
    obtain ⟨h1, h2, h3⟩ := h
    have e1 := h021 h3 h2
    have e2 := h102 h1 h3
    have e3 := h210 h2 h1
    rcases hne' with hne' | hne' | hne' <;> apply hne' <;> linarith

-- The probability of a disjunction is at most the sum of the probabilities.
private theorem ite_or_le (A B : Prop) [Decidable A] [Decidable B] {w : ℝ} (hw : 0 ≤ w) :
    (if A ∨ B then w else 0) ≤ (if A then w else 0) + (if B then w else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB, hw]

-- An explicit rate: `c_n ≤ C / n` for `n ≥ 1`.
theorem exists_cycleProb_le {p : StrictWeakOrder (Fin 3) → ℝ} (hp0 : ∀ B, 0 ≤ p B)
    (hp1 : ∑ B, p B = 1)
    (htrans : ∀ x y z : Fin 3, x ≠ y → y ≠ z → x ≠ z → prefProb p y x ≤ prefProb p x y →
      prefProb p z y ≤ prefProb p y z → prefProb p z x ≤ prefProb p x z)
    (hne : ∃ x y : Fin 3, x ≠ y ∧ prefProb p x y ≠ prefProb p y x) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → cycleProb p n ≤ C / n := by
  obtain ⟨hneg, hpos⟩ := exists_neg_and_exists_pos htrans hne
  -- The first cyclic direction, bounded through a pair that the population orders against it.
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, ∀ n : ℕ, 0 < n →
      ∑ v : Fin n → StrictWeakOrder (Fin 3),
        (if prefCount v 1 0 < prefCount v 0 1 ∧ prefCount v 2 1 < prefCount v 1 2 ∧
            prefCount v 0 2 < prefCount v 2 0 then ∏ k, p (v k) else 0) ≤ C₁ / n := by
    rcases hneg with h | h | h
    · exact ⟨_, fun n hn => sum_ite_le_div hp0 hp1 h hn _ fun v hv => hv.1⟩
    · exact ⟨_, fun n hn => sum_ite_le_div hp0 hp1 h hn _ fun v hv => hv.2.1⟩
    · exact ⟨_, fun n hn => sum_ite_le_div hp0 hp1 h hn _ fun v hv => hv.2.2⟩
  -- The second cyclic direction, likewise.
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, ∀ n : ℕ, 0 < n →
      ∑ v : Fin n → StrictWeakOrder (Fin 3),
        (if prefCount v 0 1 < prefCount v 1 0 ∧ prefCount v 1 2 < prefCount v 2 1 ∧
            prefCount v 2 0 < prefCount v 0 2 then ∏ k, p (v k) else 0) ≤ C₂ / n := by
    rcases hpos with h | h | h
    · exact ⟨_, fun n hn => sum_ite_le_div hp0 hp1 h hn _ fun v hv => hv.1⟩
    · exact ⟨_, fun n hn => sum_ite_le_div hp0 hp1 h hn _ fun v hv => hv.2.1⟩
    · exact ⟨_, fun n hn => sum_ite_le_div hp0 hp1 h hn _ fun v hv => hv.2.2⟩
  refine ⟨C₁ + C₂, fun n hn => ?_⟩
  rw [add_div]
  refine le_trans ?_ (add_le_add (hC₁ n hn) (hC₂ n hn))
  rw [cycleProb, ← sum_add_distrib]
  exact sum_le_sum fun v _ => ite_or_le _ _ (prod_nonneg fun k _ => hp0 _)

/-- **Majority cycles vanish unless the culture is indifferent.** Let `p` be a probability
distribution on the strict weak orders over `C = {a, b, c}` (`Fin 3`, with `a = 0`, `b = 1` and
`c = 2`), given by its values `p B ≥ 0`, which sum to `1`, and write `p_xy` for the probability
that an order drawn from `p` ranks `x` strictly above `y` (`prefProb`). Suppose that the
population's weak majority relation is transitive: for all distinct candidates `x, y, z`,
`p_xy ≥ p_yx` and `p_yz ≥ p_zy` imply `p_xz ≥ p_zx`. If `p_xy ≠ p_yx` for some pair `x ≠ y`,
then the probability `c_n` (`cycleProb p n`) that the strict majority relation of `n` orders
drawn independently from `p` is a cycle tends to `0` as `n → ∞`.

Source's version: Tsetlin, Regenwetter and Grofman state that the limit of `c_n` is positive only
if `p_ab = p_ba`, `p_bc = p_cb` and `p_ac = p_ca`, and their proof shows that each cyclic direction
has probability at most that of the sample reversing a pair that the population orders strictly,
which tends to `0` (Theorem 1 and its proof in the Appendix). The conclusion here, that `c_n`
tends to `0` when some pair is not tied, does not presuppose that the limit exists.

Source: I. Tsetlin, M. Regenwetter and B. Grofman, "The impartial culture maximizes the
probability of majority cycles", Soc. Choice Welf. 21 (2003) 387–398 (the version read: the
published version on B. Grofman's UC Irvine page), Theorem 1 and the Appendix. -/
theorem cycleProb_tendsto_zero {p : StrictWeakOrder (Fin 3) → ℝ} (hp0 : ∀ B, 0 ≤ p B)
    (hp1 : ∑ B, p B = 1)
    (htrans : ∀ x y z : Fin 3, x ≠ y → y ≠ z → x ≠ z → prefProb p y x ≤ prefProb p x y →
      prefProb p z y ≤ prefProb p y z → prefProb p z x ≤ prefProb p x z)
    (hne : ∃ x y : Fin 3, x ≠ y ∧ prefProb p x y ≠ prefProb p y x) :
    Tendsto (cycleProb p) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_cycleProb_le hp0 hp1 htrans hne
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_
    (tendsto_const_div_atTop_nhds_zero_nat C)
  · exact sum_nonneg fun v _ => by
      split_ifs
      · exact prod_nonneg fun k _ => hp0 _
      · exact le_rfl
  · filter_upwards [eventually_gt_atTop 0] with n hn using hC n hn

end MathlibExt.GameTheory.SocialChoice.MajorityCyclesVanish
