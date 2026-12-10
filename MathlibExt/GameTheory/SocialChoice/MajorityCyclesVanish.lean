/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Defs.Unbundled
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import MathlibExt.Probability.Concentration.BoundedDifferences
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

The candidates are `Fin 3`, with `a = 0`, `b = 1` and `c = 2`. A strict weak order is a
`Bool`-valued relation, so that there are finitely many, and `B.1 x y` says that `B` ranks `x`
strictly above `y`. A probability distribution on the strict weak orders is given by its values
`p B ≥ 0`, which sum to `1`, and `c_n` is the exact finite sum, over the profiles
`v : Fin n → StrictWeakOrder (Fin 3)`, of the product weights `∏_k p (v k)` of the profiles with
a majority cycle.

Transitivity of the population's weak majority, together with a pair that is not tied, leaves in
each of the two cyclic directions a pair that the population orders strictly against that
direction (`exists_neg_and_exists_pos`). A cycle in that direction needs the sample to reverse
that pair. McDiarmid's inequality on a finite product space, `mcdiarmid_product_general`, bounds
the probability of such a reversal by `exp (-n μ² / 2)`, where `μ ≠ 0` is the population's
margin on the pair (`sum_ite_nonneg_le_exp`). So `c_n ≤ 2 exp (-a n)` for `n ≥ 1` and some
`a > 0` (`exists_cycleProb_le`). The source's proof uses the law of large numbers at this step;
the concentration inequality gives it here, with an exponential rate.

Public helpers: `isStrictWeakOrder_iff`, which makes `IsStrictWeakOrder` decidable on a finite
type; `sum_ite_nonneg_le_exp` (the reversal bound for independent draws);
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

/-- **Strict weak orders.** For a type `C`, a strict weak order on `C` is a relation on `C` that is
irreflexive and transitive and whose incomparability is transitive: if neither of `x, y` is above
the other, and neither of `y, z`, then neither of `x, z`. A strict weak order `B` ranks `x`
strictly above `y` when the relation holds between `x` and `y`.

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
strictly above `y`. When `p` is a probability distribution, given by its values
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

/-- **Majority cycle of a profile of strict weak orders.** The strict majority relation of a profile
`v` of `n` strict weak orders over `C = {a, b, c}` (`Fin 3`, with `a = 0`, `b = 1`, `c = 2`) is a
cycle if `N_ab > N_ba`, `N_bc > N_cb` and `N_ca > N_ac`, or `N_ab < N_ba`, `N_bc < N_cb` and
`N_ca < N_ac`, where `N_xy` is the number of orders of `v` ranking `x` strictly above `y`.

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

/-! ### Concentration of a sum over independent draws -/

section Concentration

variable {α : Type*} [Fintype α]

-- The sum, over all profiles, of a product of functions of the coordinates.
private theorem sum_prod_mul (p : α → ℝ) {n : ℕ} (e : Fin n → α → ℝ) :
    ∑ v : Fin n → α, (∏ k, p (v k)) * ∏ k, e k (v k) = ∏ k, ∑ a, p a * e k a := by
  rw [Fintype.prod_sum (fun k a => p a * e k a)]
  exact sum_congr rfl fun v _ => (prod_mul_distrib).symm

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

-- For `n ≥ 1` independent draws from `p` and a function `f` with `|f| ≤ 1` and negative mean `μ`,
-- the sum of the `f (v k)` is nonnegative with probability at most `exp (-n μ² / 2)`: McDiarmid's
-- inequality `mcdiarmid_product_general`, with bounded differences `2`.
theorem sum_ite_nonneg_le_exp [Nonempty α] {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) {f : α → ℝ} (hf : ∀ a, |f a| ≤ 1) (hμ : ∑ a, p a * f a < 0) {n : ℕ}
    (hn : 0 < n) :
    ∑ v : Fin n → α, (if 0 ≤ ∑ k, f (v k) then ∏ k, p (v k) else 0) ≤
      Real.exp (-(n * (∑ a, p a * f a) ^ 2) / 2) := by
  obtain ⟨μ, hμeq⟩ : ∃ μ, ∑ a, p a * f a = μ := ⟨_, rfl⟩
  rw [hμeq] at hμ ⊢
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmean : ∑ y : Fin n → α, (∏ i, p (y i)) * ∑ k, f (y k) = n * μ := by
    simp only [mul_sum]
    rw [sum_comm]
    simp [sum_prod_mul_apply p hp1 f, hμeq]
  have hbd : ∀ (i : Fin n) (x y : Fin n → α), (∀ j, j ≠ i → x j = y j) →
      |∑ k, f (x k) - ∑ k, f (y k)| ≤ 2 := by
    intro i x y hxy
    rw [← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ i),
      sum_eq_zero fun j hj => by rw [hxy j (ne_of_mem_erase hj), sub_self], add_zero]
    calc |f (x i) - f (y i)| ≤ |f (x i)| + |f (y i)| := abs_sub _ _
      _ ≤ 2 := by linarith [hf (x i), hf (y i)]
  have ht : 0 < -(n * μ) := by nlinarith
  have h := mcdiarmid_product_general (α := fun _ : Fin n => α) (fun _ => p) (fun _ => hp0)
    (fun _ => hp1) (fun v => ∑ k, f (v k)) (fun _ => 2) (fun _ => by norm_num) (-(n * μ)) ht hbd
  rw [hmean] at h
  rw [← sum_filter]
  have hev : univ.filter (fun v : Fin n → α => 0 ≤ ∑ k, f (v k)) =
      univ.filter (fun v : Fin n → α => -(n * μ) ≤ ∑ k, f (v k) - n * μ) := by
    ext v
    simp only [mem_filter, mem_univ, true_and]
    constructor <;> intro h <;> linarith
  rw [hev]
  refine h.trans (le_of_eq ?_)
  congr 1
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Concentration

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
private theorem abs_indicator_sub_le (B : StrictWeakOrder (Fin 3)) (x y : Fin 3) :
    |(if B.1 x y then (1 : ℝ) else 0) - (if B.1 y x then 1 else 0)| ≤ 1 := by
  split_ifs <;> norm_num

instance : Nonempty (StrictWeakOrder (Fin 3)) :=
  ⟨⟨fun _ _ => false, (isStrictWeakOrder_iff _).2 (by decide)⟩⟩

-- If the population ranks `y` strictly above `x`, then with `n ≥ 1` independent draws, any event
-- that forces `N_xy > N_yx` has probability at most `exp (-a n)`, where `a = (p_xy - p_yx)² / 2`.
private theorem exists_sum_ite_le_exp {p : StrictWeakOrder (Fin 3) → ℝ} (hp0 : ∀ B, 0 ≤ p B)
    (hp1 : ∑ B, p B = 1) {x y : Fin 3} (hxy : prefProb p x y < prefProb p y x)
    (P : ∀ n : ℕ, (Fin n → StrictWeakOrder (Fin 3)) → Prop) [∀ n, DecidablePred (P n)]
    (hP : ∀ n v, P n v → prefCount v y x < prefCount v x y) :
    ∃ a > 0, ∀ n : ℕ, 0 < n →
      ∑ v : Fin n → StrictWeakOrder (Fin 3), (if P n v then ∏ k, p (v k) else 0) ≤
        Real.exp (-(a * n)) := by
  have hμ : prefProb p x y - prefProb p y x ≠ 0 := sub_ne_zero.2 hxy.ne
  refine ⟨(prefProb p x y - prefProb p y x) ^ 2 / 2, by positivity, fun n hn => ?_⟩
  have h := sum_ite_nonneg_le_exp hp0 hp1 (f := fun B =>
      (if B.1 x y then (1 : ℝ) else 0) - (if B.1 y x then 1 else 0))
    (fun B => abs_indicator_sub_le B x y)
    (by rw [prefProb_sub_prefProb]; linarith) hn
  rw [prefProb_sub_prefProb] at h
  have e : -(↑n * (prefProb p x y - prefProb p y x) ^ 2) / 2 =
      -((prefProb p x y - prefProb p y x) ^ 2 / 2 * n) := by ring
  rw [e] at h
  refine le_trans (sum_le_sum fun v _ => ?_) h
  by_cases hv : P n v
  · have key : 0 ≤ ∑ k, ((if (v k).1 x y then (1 : ℝ) else 0) -
        (if (v k).1 y x then 1 else 0)) := by
      rw [← prefCount_sub_prefCount, sub_nonneg, Nat.cast_le]
      exact (hP n v hv).le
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

-- An exponential rate: `c_n ≤ 2 exp (-a n)` for `n ≥ 1`, for some `a > 0`.
theorem exists_cycleProb_le {p : StrictWeakOrder (Fin 3) → ℝ} (hp0 : ∀ B, 0 ≤ p B)
    (hp1 : ∑ B, p B = 1)
    (htrans : ∀ x y z : Fin 3, x ≠ y → y ≠ z → x ≠ z → prefProb p y x ≤ prefProb p x y →
      prefProb p z y ≤ prefProb p y z → prefProb p z x ≤ prefProb p x z)
    (hne : ∃ x y : Fin 3, x ≠ y ∧ prefProb p x y ≠ prefProb p y x) :
    ∃ a > 0, ∀ n : ℕ, 0 < n → cycleProb p n ≤ 2 * Real.exp (-(a * n)) := by
  obtain ⟨hneg, hpos⟩ := exists_neg_and_exists_pos htrans hne
  -- The first cyclic direction, bounded through a pair that the population orders against it.
  obtain ⟨a₁, ha₁, h₁⟩ : ∃ a > 0, ∀ n : ℕ, 0 < n →
      ∑ v : Fin n → StrictWeakOrder (Fin 3),
        (if prefCount v 1 0 < prefCount v 0 1 ∧ prefCount v 2 1 < prefCount v 1 2 ∧
            prefCount v 0 2 < prefCount v 2 0 then ∏ k, p (v k) else 0) ≤
          Real.exp (-(a * n)) := by
    rcases hneg with h | h | h
    · exact exists_sum_ite_le_exp hp0 hp1 h _ fun _ _ hv => hv.1
    · exact exists_sum_ite_le_exp hp0 hp1 h _ fun _ _ hv => hv.2.1
    · exact exists_sum_ite_le_exp hp0 hp1 h _ fun _ _ hv => hv.2.2
  -- The second cyclic direction, likewise.
  obtain ⟨a₂, ha₂, h₂⟩ : ∃ a > 0, ∀ n : ℕ, 0 < n →
      ∑ v : Fin n → StrictWeakOrder (Fin 3),
        (if prefCount v 0 1 < prefCount v 1 0 ∧ prefCount v 1 2 < prefCount v 2 1 ∧
            prefCount v 2 0 < prefCount v 0 2 then ∏ k, p (v k) else 0) ≤
          Real.exp (-(a * n)) := by
    rcases hpos with h | h | h
    · exact exists_sum_ite_le_exp hp0 hp1 h _ fun _ _ hv => hv.1
    · exact exists_sum_ite_le_exp hp0 hp1 h _ fun _ _ hv => hv.2.1
    · exact exists_sum_ite_le_exp hp0 hp1 h _ fun _ _ hv => hv.2.2
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, fun n hn => ?_⟩
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e₁ : Real.exp (-(a₁ * n)) ≤ Real.exp (-(min a₁ a₂ * n)) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_left a₁ a₂])
  have e₂ : Real.exp (-(a₂ * n)) ≤ Real.exp (-(min a₁ a₂ * n)) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_right a₁ a₂])
  calc cycleProb p n
      ≤ ∑ v : Fin n → StrictWeakOrder (Fin 3),
          ((if prefCount v 1 0 < prefCount v 0 1 ∧ prefCount v 2 1 < prefCount v 1 2 ∧
              prefCount v 0 2 < prefCount v 2 0 then ∏ k, p (v k) else 0) +
            (if prefCount v 0 1 < prefCount v 1 0 ∧ prefCount v 1 2 < prefCount v 2 1 ∧
              prefCount v 2 0 < prefCount v 0 2 then ∏ k, p (v k) else 0)) :=
        sum_le_sum fun v _ => ite_or_le _ _ (prod_nonneg fun k _ => hp0 _)
    _ ≤ Real.exp (-(a₁ * n)) + Real.exp (-(a₂ * n)) := by
        rw [sum_add_distrib]
        exact add_le_add (h₁ n hn) (h₂ n hn)
    _ ≤ 2 * Real.exp (-(min a₁ a₂ * n)) := by linarith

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
  obtain ⟨a, ha, hC⟩ := exists_cycleProb_le hp0 hp1 htrans hne
  have hlim : Tendsto (fun n : ℕ => 2 * Real.exp (-(a * n))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
    simpa [Function.comp_def] using h.const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hlim
  · exact sum_nonneg fun v _ => by
      split_ifs
      · exact prod_nonneg fun k _ => hp0 _
      · exact le_rfl
  · filter_upwards [eventually_gt_atTop 0] with n hn using hC n hn

end MathlibExt.GameTheory.SocialChoice.MajorityCyclesVanish
