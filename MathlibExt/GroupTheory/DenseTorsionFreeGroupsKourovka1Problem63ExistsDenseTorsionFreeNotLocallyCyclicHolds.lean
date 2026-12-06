/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Finset.Defs
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Data.Int.Order.Units
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.OrderOfElement


/-!
# Dense torsion-free groups that are not locally cyclic (Kourovka Notebook Problem 1.63(a))

We prove the positive answer to Kourovka Problem 1.63(a) with an explicit group rather than
Adian's construction. Its elements are the finitely supported `v : ℚ →₀ ℤ` with an even number of
odd values. The sign of `v` at `x` is `(-1) ^ k`, where `k` counts the odd values of `v` at points
`y ≤ x` together with those at points of `(0, 1]`, and `v * w` adds to `v` the function `w` with
each value multiplied by the sign of `v` there. The elements with only even values (translations)
form an abelian subgroup, and `v * v` is `2 v` on the points where the sign of `v` is `1` and `0`
elsewhere.

* Torsion-freeness: every square is a translation, whose powers are its multiples, so it remains
  to see that `v * v = 1` forces `v = 0`. If `v` has odd values, the signs of `v` at the least and
  the largest point where it is odd have product `-1`, since there are evenly many such points, so
  `v * v` does not vanish at one of them.
* Density: a nontrivial isolated subgroup `H` contains the nonzero square of one of its elements,
  a translation by `2 w`, and halving `w` while all its values are even we may assume `w` has an
  odd value. Adding to `w` the value `1` at `x - ε` for each odd value of `w` at `x`, with `ε > 0`
  small, gives `y` with `y * y = 2 w` and sign `-1` at some point `z`. Then `y` and `y` plus `2`
  at `z` lie in `H`, so the translation by `2` at `z` does. For `a < b`, the element with value
  `1` at `a` and `b` moves this from `b` to `a` when both or neither lie in `(0, 1]`, and from
  `a` to `b` otherwise; these moves reach every point. So `H` contains every translation, and
  then every element, as its square is a translation.
* Not locally cyclic: the translation by `2` at `2` does not commute with the element with value
  `1` at `2` and `3`.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.63 (P. G.
Kontorovich); resolution: S. I. Adian, On some torsion-free groups, Math. USSR-Izv. 5 (1971),
475-484.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.DenseTorsionFreeGroupsKourovka1Problem63Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.63 (P. G.
Kontorovich). UnsolvedMath record UM-00700054 (`KOU-1.63`), dataset ulamai/UnsolvedMath v1.8.0.

A subgroup `H` is isolated if `xⁿ ∈ H` with `n ≥ 1` implies `x ∈ H`; dense means the only isolated
subgroups are `1` and `G`. Locally cyclic means every finitely generated subgroup is cyclic, and
torsion-free is Mathlib's `IsMulTorsionFree` (for a group: no element other than `1` has finite
order, `isMulTorsionFree_iff_not_isOfFinOrder`).
-/

/-- The subgroup `H` is isolated: `xⁿ ∈ H` with `n ≥ 1` implies `x ∈ H`. -/
def IsIsolated {G : Type} [Group G] (H : Subgroup G) : Prop :=
  ∀ (x : G) (n : ℕ), 0 < n → x ^ n ∈ H → x ∈ H

/-- `G` is dense: its only isolated subgroups are the trivial subgroup and `G` itself. -/
def IsDense (G : Type) [Group G] : Prop :=
  ∀ H : Subgroup G, IsIsolated H → H = ⊥ ∨ H = ⊤

/-- `G` is locally cyclic: every finitely generated subgroup is cyclic. -/
def IsLocallyCyclic (G : Type) [Group G] : Prop :=
  ∀ s : Finset G, IsCyclic (Subgroup.closure (s : Set G))

/-- Kourovka 1.63(a) (P. G. Kontorovich): there is a dense torsion-free group that is not locally
cyclic. -/
def existsDenseTorsionFreeNotLocallyCyclic : Prop :=
  ∃ (G : Type) (_ : Group G), IsMulTorsionFree G ∧ IsDense G ∧ ¬ IsLocallyCyclic G

end MathlibExt.GroupTheory.DenseTorsionFreeGroupsKourovka1Problem63Wanted

end

noncomputable section

namespace MathlibExt.GroupTheory.DenseTorsionFreeGroupsKourovka1Problem63Wanted

/-- Membership in `(0, 1]`: an odd value at such a point flips the sign everywhere. -/
private def inI (y : ℚ) : Prop := 0 < y ∧ y ≤ 1

private instance : DecidablePred inI := fun y => inferInstanceAs (Decidable (0 < y ∧ y ≤ 1))

/-- The sign `(-1) ^ ([y ≤ x] + [y ∈ (0, 1]])` contributed at `x` by an odd value at `y`. -/
private def sgn (y x : ℚ) : ℤˣ := if (y ≤ x ↔ inI y) then 1 else -1

/-- The product of `c y ^ v y`; only the points where `v` is odd matter. -/
private def P (c : ℚ → ℤˣ) (v : ℚ →₀ ℤ) : ℤˣ := v.prod fun y n => c y ^ n

/-- The sign of `v` at `x`. -/
private def sig (v : ℚ →₀ ℤ) (x : ℚ) : ℤˣ := P (fun y => sgn y x) v

/-- The function `w` with its value at each `x` multiplied by the sign of `u` at `x`. -/
private def tw (u w : ℚ →₀ ℤ) : ℚ →₀ ℤ :=
  Finsupp.onFinset w.support (fun x => (sig u x : ℤ) * w x) fun x hx => by
    simpa using right_ne_zero_of_mul hx

private lemma tw_apply (u w : ℚ →₀ ℤ) (x : ℚ) : tw u w x = (sig u x : ℤ) * w x := rfl

private lemma P_add (c : ℚ → ℤˣ) (f g : ℚ →₀ ℤ) : P c (f + g) = P c f * P c g := by
  classical
  exact Finsupp.prod_add_index (fun _ _ => zpow_zero _) fun _ _ _ _ => zpow_add _ _ _

private lemma P_zero (c : ℚ → ℤˣ) : P c 0 = 1 := Finsupp.prod_zero_index

private lemma P_single (c : ℚ → ℤˣ) (y : ℚ) (n : ℤ) : P c (Finsupp.single y n) = c y ^ n :=
  Finsupp.prod_single_index (zpow_zero _)

private lemma P_even (c : ℚ → ℤˣ) (f : ℚ →₀ ℤ) (h : ∀ x, Even (f x)) : P c f = 1 := by
  refine Finset.prod_eq_one fun x _ => ?_
  obtain ⟨k, hk⟩ := h x
  change c x ^ f x = 1
  rw [hk, zpow_add, Int.units_mul_self]

private lemma P_congr (c : ℚ → ℤˣ) (f g : ℚ →₀ ℤ) (h : ∀ x, Even (f x - g x)) :
    P c f = P c g := by
  rw [← add_sub_cancel g f, P_add, P_even c (f - g) (by simpa using h), mul_one]

private lemma even_tw_sub (u w : ℚ →₀ ℤ) (x : ℚ) : Even (tw u w x - w x) := by
  rw [tw_apply]
  rcases Int.units_eq_one_or (sig u x) with h | h
  · simp [h]
  · exact ⟨-w x, by rw [h, Units.val_neg, Units.val_one]; ring⟩

private lemma even_tw_neg_sub (u w : ℚ →₀ ℤ) (x : ℚ) : Even (tw u (-w) x - w x) := by
  rw [tw_apply]
  rcases Int.units_eq_one_or (sig u x) with h | h
  · exact ⟨-w x, by rw [h, Units.val_one, Finsupp.neg_apply]; ring⟩
  · simp [h]

private lemma sig_add (f g : ℚ →₀ ℤ) (x : ℚ) : sig (f + g) x = sig f x * sig g x :=
  P_add _ f g

private lemma sig_neg (f : ℚ →₀ ℤ) (x : ℚ) : sig (-f) x = sig f x :=
  P_congr _ _ _ fun y => ⟨-f y, by simp; ring⟩

private lemma sig_tw (u w : ℚ →₀ ℤ) (x : ℚ) : sig (tw u w) x = sig w x :=
  P_congr _ _ _ (even_tw_sub u w)

/-- The group: finitely supported `v : ℚ →₀ ℤ` with an even number of odd values, under
`v * w = v + tw v w`. -/
@[ext] private structure Elt : Type where
  v : ℚ →₀ ℤ
  even : P (fun _ => -1) v = 1

private instance : Mul Elt :=
  ⟨fun a b => ⟨a.v + tw a.v b.v, by
    rw [P_add, P_congr _ _ _ (even_tw_sub a.v b.v), a.even, b.even, one_mul]⟩⟩

private instance : One Elt := ⟨⟨0, P_zero _⟩⟩

private instance : Inv Elt :=
  ⟨fun a => ⟨tw a.v (-a.v), by rw [P_congr _ _ _ (even_tw_neg_sub a.v a.v), a.even]⟩⟩

private lemma mul_v (a b : Elt) : (a * b).v = a.v + tw a.v b.v := rfl
private lemma one_v : (1 : Elt).v = 0 := rfl
private lemma inv_v (a : Elt) : a⁻¹.v = tw a.v (-a.v) := rfl

private instance : Group Elt := Group.ofLeftAxioms
  (fun a b c => by
    ext x
    simp only [mul_v, tw_apply, Finsupp.add_apply, sig_add, sig_tw, Units.val_mul]
    ring)
  (fun a => by
    ext x
    simp [mul_v, one_v, tw_apply, sig, P_zero])
  (fun a => by
    ext x
    simp only [mul_v, inv_v, one_v, tw_apply, Finsupp.add_apply, sig_tw, Finsupp.neg_apply,
      Finsupp.coe_zero, Pi.zero_apply, sig_neg]
    ring)

private lemma sq_v (a : Elt) (x : ℚ) : (a * a).v x = a.v x + (sig a.v x : ℤ) * a.v x := rfl

private lemma sig_mul (a b : Elt) (x : ℚ) : sig (a * b).v x = sig a.v x * sig b.v x := by
  rw [mul_v, sig_add, sig_tw]

/-- The translation by `2 • f`; these elements form an abelian subgroup. -/
private def ofEven (f : ℚ →₀ ℤ) : Elt := ⟨2 • f, P_even _ _ fun x => ⟨f x, by simp [two_mul]⟩⟩

private lemma ofEven_v (f : ℚ →₀ ℤ) : (ofEven f).v = 2 • f := rfl

private lemma sig_two_smul (f : ℚ →₀ ℤ) (x : ℚ) : sig (2 • f) x = 1 :=
  P_even _ _ fun y => ⟨f y, by simp [two_mul]⟩

private lemma ofEven_mul (f g : ℚ →₀ ℤ) : ofEven f * ofEven g = ofEven (f + g) := by
  ext x
  simp [mul_v, ofEven_v, tw_apply, sig_two_smul]

private lemma ofEven_zero : ofEven 0 = 1 := by
  ext x
  simp [ofEven_v, one_v]

private lemma ofEven_inv (f : ℚ →₀ ℤ) : (ofEven f)⁻¹ = ofEven (-f) := by
  ext x
  simp [inv_v, ofEven_v, tw_apply, sig_two_smul]

private lemma ofEven_pow (f : ℚ →₀ ℤ) (n : ℕ) : ofEven f ^ n = ofEven (n • f) := by
  induction n with
  | zero => simp [ofEven_zero]
  | succ n ih => rw [pow_succ, ih, ofEven_mul, add_smul, one_smul]

private lemma exists_ofEven (a : Elt) (h : ∀ x, Even (a.v x)) : ∃ f, a = ofEven f := by
  refine ⟨Finsupp.mapRange (· / 2) (by simp) a.v, ?_⟩
  ext x
  simp only [ofEven_v, Finsupp.smul_apply, Finsupp.mapRange_apply]
  exact (Int.mul_ediv_cancel' (even_iff_two_dvd.mp (h x))).symm

private lemma even_sq (a : Elt) (x : ℚ) : Even ((a * a).v x) := by
  rw [sq_v]
  rcases Int.units_eq_one_or (sig a.v x) with h | h <;> simp [h]

/-- The points where `f` is odd. -/
private def O (f : ℚ →₀ ℤ) : Finset ℚ := f.support.filter fun y => Odd (f y)

private lemma units_zpow (c : ℤˣ) (n : ℤ) : c ^ n = if Odd n then c else 1 := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · have : ¬ Odd (2 * k) := Int.not_odd_iff_even.mpr (even_two_mul k)
    simp only [this, ite_false, zpow_mul, zpow_two, Int.units_mul_self, one_zpow]
  · simp only [odd_two_mul_add_one k, ite_true, zpow_add_one, zpow_mul, zpow_two,
      Int.units_mul_self, one_zpow, one_mul]

private lemma P_eq (c : ℚ → ℤˣ) (f : ℚ →₀ ℤ) : P c f = ∏ y ∈ O f, c y := by
  rw [O, Finset.prod_filter]
  exact Finset.prod_congr rfl fun y _ => units_zpow _ _

private lemma sgn_mul_sgn {m M y : ℚ} (h1 : m ≤ y) (h2 : y ≤ M) :
    sgn y m * sgn y M = -1 * if y = m then -1 else 1 := by
  by_cases hym : y = m
  · subst hym
    simp only [sgn, le_refl, h2, true_iff]
    split_ifs <;> decide
  · have : ¬ y ≤ m := fun h => hym (le_antisymm h h1)
    simp only [sgn, this, h2, false_iff, true_iff, hym, ite_false]
    split_ifs <;> simp_all

private lemma eq_one_of_mul_self (a : Elt) (h : a * a = 1) : a = 1 := by
  have h0 : ∀ x, a.v x + (sig a.v x : ℤ) * a.v x = 0 := fun x => by
    rw [← sq_v, h, one_v, Finsupp.coe_zero, Pi.zero_apply]
  have hneg : ∀ x, a.v x ≠ 0 → sig a.v x = -1 := by
    intro x hx
    rcases Int.units_eq_one_or (sig a.v x) with hs | hs
    · have := h0 x
      rw [hs, Units.val_one] at this
      omega
    · exact hs
  rcases (O a.v).eq_empty_or_nonempty with hO | hne
  · ext x
    have hs : sig a.v x = 1 := by rw [sig, P_eq, hO, Finset.prod_empty]
    have := h0 x
    rw [hs, Units.val_one] at this
    rw [one_v, Finsupp.coe_zero, Pi.zero_apply]
    omega
  · have hm : (O a.v).min' hne ∈ O a.v := Finset.min'_mem _ _
    have hM : (O a.v).max' hne ∈ O a.v := Finset.max'_mem _ _
    have hpar : ∏ y ∈ O a.v, (-1 : ℤˣ) = 1 := by rw [← P_eq]; exact a.even
    have key : sig a.v ((O a.v).min' hne) * sig a.v ((O a.v).max' hne) = -1 := by
      rw [sig, sig, P_eq, P_eq, ← Finset.prod_mul_distrib,
        Finset.prod_congr rfl fun y hy => sgn_mul_sgn (Finset.min'_le _ _ hy)
          (Finset.le_max' _ _ hy), Finset.prod_mul_distrib, hpar, Finset.prod_ite_eq']
      simp [hm]
    rw [hneg _ (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hm).1),
      hneg _ (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hM).1)] at key
    exact absurd key (by decide)

private lemma sgn_le {y x : ℚ} (h : y ≤ x) : sgn y x = if inI y then 1 else -1 := by
  simp [sgn, h]

private lemma sgn_lt {y x : ℚ} (h : x < y) : sgn y x = if inI y then -1 else 1 := by
  simp only [sgn, not_le.mpr h, false_iff]
  split_ifs <;> simp_all

/-- The translation by `2` at `z`. -/
private def δ (z : ℚ) : Elt := ofEven (Finsupp.single z 1)

private lemma gen (H : Subgroup Elt) (hH : IsIsolated H) (y : Elt) (hy : y * y ∈ H) (z : ℚ)
    (hz : sig y.v z = -1) : δ z ∈ H := by
  have hy' : y ∈ H := hH y 2 two_pos (by rwa [pow_two])
  have hsq : (δ z * y) * (δ z * y) = y * y := by
    ext x
    rw [sq_v, sq_v, sig_mul]
    simp only [δ, ofEven_v, sig_two_smul, one_mul, mul_v, tw_apply, Units.val_one,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases hxz : z = x
    · subst hxz
      simp [hz]
    · simp [hxz]
  have h1 : δ z * y ∈ H := hH _ 2 two_pos (by rw [pow_two, hsq]; exact hy)
  simpa using H.mul_mem h1 (H.inv_mem hy')

/-- The element with value `1` at `a` and at `b`. -/
private def pr (a b : ℚ) : Elt :=
  ⟨Finsupp.single a 1 + Finsupp.single b 1, by rw [P_add, P_single, P_single]; decide⟩

private lemma sig_pr (a b x : ℚ) : sig (pr a b).v x = sgn a x * sgn b x := by
  rw [pr, sig, P_add, P_single, P_single, zpow_one, zpow_one]

private lemma pr_sq {a b : ℚ} (hab : a ≠ b) (ha : sig (pr a b).v a = -1)
    (hb : sig (pr a b).v b = 1) : pr a b * pr a b = δ b := by
  ext x
  rw [sq_v]
  simp only [pr, δ, ofEven_v, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply]
  by_cases hxa : a = x
  · subst hxa
    have : sig (pr a b).v a = sig (Finsupp.single a 1 + Finsupp.single b 1) a := rfl
    rw [← this, ha]
    simp [hab.symm]
  · by_cases hxb : b = x
    · subst hxb
      have : sig (pr a b).v b = sig (Finsupp.single a 1 + Finsupp.single b 1) b := rfl
      rw [← this, hb]
      simp [hxa]
    · simp [hxa, hxb]

private lemma step_left (H : Subgroup Elt) (hH : IsIsolated H) {a b : ℚ} (hab : a < b)
    (hI : inI a ↔ inI b) (hb : δ b ∈ H) : δ a ∈ H := by
  have ha' : sig (pr a b).v a = -1 := by
    rw [sig_pr, sgn_le le_rfl, sgn_lt hab]
    by_cases h1 : inI a <;> by_cases h2 : inI b <;> simp [h1, h2] at hI ⊢
  have hb' : sig (pr a b).v b = 1 := by
    rw [sig_pr, sgn_le hab.le, sgn_le le_rfl]
    by_cases h1 : inI a <;> by_cases h2 : inI b <;> simp [h1, h2] at hI ⊢
  exact gen H hH _ (by rw [pr_sq hab.ne ha' hb']; exact hb) a ha'

private lemma step_right (H : Subgroup Elt) (hH : IsIsolated H) {a b : ℚ} (hab : a < b)
    (hI : inI a ↔ ¬ inI b) (ha : δ a ∈ H) : δ b ∈ H := by
  have hb' : sig (pr b a).v b = -1 := by
    rw [sig_pr, sgn_le le_rfl, sgn_le hab.le]
    by_cases h1 : inI a <;> by_cases h2 : inI b <;> simp [h1, h2] at hI ⊢
  have ha' : sig (pr b a).v a = 1 := by
    rw [sig_pr, sgn_lt hab, sgn_le le_rfl]
    by_cases h1 : inI a <;> by_cases h2 : inI b <;> simp [h1, h2] at hI ⊢
  exact gen H hH _ (by rw [pr_sq hab.ne' hb' ha']; exact ha) b hb'

private lemma reach (H : Subgroup Elt) (hH : IsIsolated H) {p : ℚ} (hp : δ p ∈ H) (q : ℚ) :
    δ q ∈ H := by
  have i0 : ¬ inI 0 := by norm_num [inI]
  have i1 : inI 1 := by norm_num [inI]
  have i12 : inI (1 / 2) := by norm_num [inI]
  have i2 : ¬ inI 2 := by norm_num [inI]
  have h20 : δ 2 ∈ H → δ 0 ∈ H :=
    step_left H hH (a := 0) (b := 2) (by norm_num) (iff_of_false i0 i2)
  have hh2 : δ (1 / 2) ∈ H → δ 2 ∈ H :=
    step_right H hH (a := 1 / 2) (b := 2) (by norm_num) (iff_of_true i12 i2)
  have h0 : δ 0 ∈ H := by
    rcases lt_trichotomy p 0 with h | rfl | h
    · exact h20 (hh2 (step_right H hH (b := 1 / 2) (by linarith)
        (iff_of_false (fun h' => by linarith [h'.1]) (not_not.mpr i12)) hp))
    · exact hp
    · by_cases h1 : p ≤ 1
      · exact h20 (step_right H hH (b := 2) (by linarith) (iff_of_true ⟨h, h1⟩ i2) hp)
      · exact step_left H hH h (iff_of_false i0 fun h' => h1 h'.2) hp
  have h1 : δ 1 ∈ H :=
    step_right H hH (a := 0) (b := 1) (by norm_num) (iff_of_false i0 (not_not.mpr i1)) h0
  have h2 : δ 2 ∈ H := step_right H hH (a := 1) (b := 2) (by norm_num) (iff_of_true i1 i2) h1
  by_cases hq : inI q
  · exact step_right H hH hq.1 (iff_of_false i0 (not_not.mpr hq)) h0
  · rcases le_or_gt q 0 with h | h
    · exact step_left H hH (b := 2) (by linarith) (iff_of_false hq i2) h2
    · have : 1 < q := by
        by_contra hc
        exact hq ⟨h, not_lt.mp hc⟩
      exact step_right H hH this (iff_of_true i1 hq) h1

private lemma exists_eps (s : Finset (ℚ × ℚ)) :
    ∃ ε > 0, ∀ p ∈ s, p.2 < p.1 → p.2 + ε < p.1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert q s _ ih =>
    obtain ⟨ε, hε, h⟩ := ih
    by_cases hq : q.2 < q.1
    · refine ⟨min ε ((q.1 - q.2) / 2), lt_min hε (by linarith), fun p hp hlt => ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hp
      · linarith [min_le_right ε ((p.1 - p.2) / 2)]
      · linarith [min_le_left ε ((q.1 - q.2) / 2), h p hp hlt]
    · refine ⟨ε, hε, fun p hp hlt => ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact absurd hlt hq
      · exact h p hp hlt

private lemma P_sum (c : ℚ → ℤˣ) (s : Finset ℚ) (f : ℚ → ℚ →₀ ℤ) :
    P c (∑ i ∈ s, f i) = ∏ i ∈ s, P c (f i) := by
  classical
  exact (Finsupp.prod_finsetSum_index (fun _ => zpow_zero _) fun _ _ _ => zpow_add _ _ _).symm

private lemma sgn_pair {w ε x : ℚ} (hε : 0 < ε) (hI : inI w ↔ inI (w - ε)) :
    sgn w x * sgn (w - ε) x = if w - ε ≤ x ∧ x < w then -1 else 1 := by
  by_cases h : inI w
  · have h' : inI (w - ε) := hI.mp h
    by_cases h1 : w ≤ x
    · have : ¬ (w - ε ≤ x ∧ x < w) := fun h2 => absurd h2.2 (not_lt.mpr h1)
      simp only [sgn_le h1, sgn_le (show w - ε ≤ x by linarith), h, h', this, ite_true,
        ite_false]
      decide
    · rw [not_le] at h1
      by_cases h2 : w - ε ≤ x
      · simp [sgn_lt h1, sgn_le h2, h, h', h1, h2]
      · rw [not_le] at h2
        simp [sgn_lt h1, sgn_lt h2, h, h', not_le.mpr h2]
  · have h' : ¬ inI (w - ε) := fun h'' => h (hI.mpr h'')
    by_cases h1 : w ≤ x
    · have : ¬ (w - ε ≤ x ∧ x < w) := fun h2 => absurd h2.2 (not_lt.mpr h1)
      simp only [sgn_le h1, sgn_le (show w - ε ≤ x by linarith), h, h', this, ite_false]
      decide
    · rw [not_le] at h1
      by_cases h2 : w - ε ≤ x
      · simp [sgn_lt h1, sgn_le h2, h, h', h1, h2]
      · rw [not_le] at h2
        simp [sgn_lt h1, sgn_lt h2, h, h', not_le.mpr h2]

private lemma exists_root (w0 : ℚ →₀ ℤ) (hW : (O w0).Nonempty) :
    ∃ y : Elt, y * y = ofEven w0 ∧ ∃ z, sig y.v z = -1 := by
  classical
  obtain ⟨ε, hε, hsep⟩ := exists_eps (O w0 ×ˢ (w0.support ∪ {0, 1}))
  have sep : ∀ w ∈ O w0, ∀ x, (w0 x ≠ 0 ∨ x = 0 ∨ x = 1) → x < w → x + ε < w := by
    intro w hw x hx hlt
    refine hsep (w, x) (Finset.mem_product.mpr ⟨hw, ?_⟩) hlt
    simp only [Finset.mem_union, Finsupp.mem_support_iff, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  have hWsupp : ∀ w ∈ O w0, w0 w ≠ 0 := fun w hw =>
    Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hw).1
  have hI : ∀ w ∈ O w0, (inI w ↔ inI (w - ε)) := by
    intro w hw
    unfold inI
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨by linarith [sep w hw 0 (Or.inr (Or.inl rfl)) h0], by linarith⟩
    · rintro ⟨h0, h1⟩
      refine ⟨by linarith, ?_⟩
      by_contra hc
      linarith [sep w hw 1 (Or.inr (Or.inr rfl)) (not_le.mp hc)]
  set u : ℚ →₀ ℤ := w0 + ∑ w ∈ O w0, Finsupp.single (w - ε) 1 with hu
  have hu_even : P (fun _ => -1) u = 1 := by
    rw [hu, P_add, P_sum, P_eq]
    simp only [P_single, zpow_one]
    exact Int.units_mul_self _
  have hsig : ∀ x, sig u x = ∏ w ∈ O w0, if w - ε ≤ x ∧ x < w then -1 else 1 := by
    intro x
    rw [sig, hu, P_add, P_sum, P_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [P_single, zpow_one, sgn_pair hε (hI w hw)]
  have hsig1 : ∀ x, w0 x ≠ 0 → sig u x = 1 := by
    intro x hx
    rw [hsig]
    refine Finset.prod_eq_one fun w hw => ?_
    have : ¬ (w - ε ≤ x ∧ x < w) := fun h => by linarith [sep w hw x (Or.inl hx) h.2, h.1]
    simp only [this, ite_false]
  have hsig2 : ∀ w1 ∈ O w0, sig u (w1 - ε) = -1 := by
    intro w1 hw1
    rw [hsig, Finset.prod_congr rfl (g := fun w => if w = w1 then -1 else 1) fun w hw => ?_]
    · simp [hw1]
    · by_cases hww : w = w1
      · subst hww
        simp [hε]
      · have : ¬ (w - ε ≤ w1 - ε ∧ w1 - ε < w) := by
          rintro ⟨h1, h2⟩
          rcases lt_or_gt_of_ne hww with h | h
          · linarith [sep w1 hw1 w (Or.inl (hWsupp w hw)) h]
          · linarith
        simp only [this, hww, ite_false]
  refine ⟨⟨u, hu_even⟩, ?_, _, hsig2 _ hW.choose_spec⟩
  ext x
  rw [sq_v]
  change u x + (sig u x : ℤ) * u x = (2 • w0) x
  have hux : u x = w0 x + ∑ w ∈ O w0, if w - ε = x then 1 else 0 := by
    simp [hu, Finsupp.single_apply]
  rcases Int.units_eq_one_or (sig u x) with hs | hs
  · have hsum : (∑ w ∈ O w0, if w - ε = x then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      have : w - ε ≠ x := by
        rintro rfl
        rw [hsig2 w hw] at hs
        exact absurd hs (by decide)
      simp [this]
    rw [hs, hux, hsum]
    simp
    ring
  · have : w0 x = 0 := by
      by_contra hx
      rw [hsig1 x hx] at hs
      exact absurd hs (by decide)
    rw [hs]
    simp [this]

private lemma pow_eq_one {a : Elt} {n : ℕ} (hn : 0 < n) (h : a ^ n = 1) : a = 1 := by
  obtain ⟨f, hf⟩ := exists_ofEven (a * a) (even_sq a)
  have h1 : ofEven (n • f) = 1 := by
    rw [← ofEven_pow, ← hf, ← pow_two, ← pow_mul, mul_comm, pow_mul, h, one_pow]
  have hf0 : f = 0 := by
    ext x
    have := congrArg (fun b : Elt => b.v x) h1
    simp [ofEven_v, one_v, hn.ne'] at this
    simpa using this
  exact eq_one_of_mul_self a (by rw [hf, hf0, ofEven_zero])

private lemma descend (H : Subgroup Elt) (hH : IsIsolated H) (n : ℕ) :
    ∀ (f : ℚ →₀ ℤ) (x0 : ℚ), f x0 ≠ 0 → (f x0).natAbs ≤ n → ofEven f ∈ H →
      ∃ w0, (O w0).Nonempty ∧ ofEven w0 ∈ H := by
  induction n with
  | zero =>
    intro f x0 hx hn _
    exact absurd (Int.natAbs_eq_zero.mp (Nat.le_zero.mp hn)) hx
  | succ n ih =>
    intro f x0 hx hn hf
    by_cases hodd : ∃ x, Odd (f x)
    · obtain ⟨x, hx'⟩ := hodd
      refine ⟨f, ⟨x, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_, hx'⟩⟩, hf⟩
      rintro h0
      rw [h0] at hx'
      exact absurd hx' (by decide)
    · have hev : ∀ x, Even (f x) := fun x => Int.not_odd_iff_even.mp fun h => hodd ⟨x, h⟩
      set g : ℚ →₀ ℤ := Finsupp.mapRange (· / 2) (by simp) f with hg
      have hfg : ∀ x, f x = 2 * g x := fun x => by
        rw [hg, Finsupp.mapRange_apply]
        exact (Int.mul_ediv_cancel' (even_iff_two_dvd.mp (hev x))).symm
      have hgH : ofEven g ∈ H := by
        refine hH _ 2 two_pos ?_
        rw [ofEven_pow]
        convert hf using 2
        ext x
        simp [hfg x]
      refine ih g x0 ?_ ?_ hgH
      · intro h0
        exact hx (by rw [hfg x0, h0, mul_zero])
      · rw [hfg x0, Int.natAbs_mul] at hn
        have : (g x0).natAbs ≠ 0 := fun h0 =>
          hx (by rw [hfg x0, Int.natAbs_eq_zero.mp h0, mul_zero])
        simp only [Int.reduceAbs] at hn
        omega

private lemma ofEven_single_mem (H : Subgroup Elt) (a : ℚ) (ha : δ a ∈ H) (b : ℤ) :
    ofEven (Finsupp.single a b) ∈ H := by
  induction b using Int.induction_on with
  | zero => simp [ofEven_zero]
  | succ k ih =>
    rw [Finsupp.single_add, ← ofEven_mul]
    exact H.mul_mem ih ha
  | pred k ih =>
    rw [sub_eq_add_neg, Finsupp.single_add, ← ofEven_mul]
    exact H.mul_mem ih (by rw [Finsupp.single_neg, ← ofEven_inv]; exact H.inv_mem ha)

private lemma isDense_elt : IsDense Elt := by
  intro H hH
  by_cases hbot : H = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨⟨g, hgH⟩, hg1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hbot
  have hg1' : g ≠ 1 := fun h => hg1 (Subtype.ext h)
  obtain ⟨f, hf⟩ := exists_ofEven (g * g) (even_sq g)
  have hf0 : f ≠ 0 := fun h => hg1' (eq_one_of_mul_self g (by rw [hf, h, ofEven_zero]))
  obtain ⟨x0, hx0⟩ := Finsupp.ne_iff.mp hf0
  obtain ⟨w0, hW, hw0H⟩ := descend H hH _ f x0 hx0 le_rfl (hf ▸ H.mul_mem hgH hgH)
  obtain ⟨y, hy, z, hz⟩ := exists_root w0 hW
  have hzH : δ z ∈ H := gen H hH y (hy ▸ hw0H) z hz
  have hall : ∀ f, ofEven f ∈ H := by
    intro f
    induction f using Finsupp.induction with
    | zero => simp [ofEven_zero]
    | single_add a b f _ _ ih =>
      rw [← ofEven_mul]
      exact H.mul_mem (ofEven_single_mem H a (reach H hH hzH a) b) ih
  rw [Subgroup.eq_top_iff']
  intro x
  obtain ⟨f, hf⟩ := exists_ofEven (x * x) (even_sq x)
  exact hH x 2 two_pos (by rw [pow_two, hf]; exact hall f)

private lemma not_isLocallyCyclic_elt : ¬ IsLocallyCyclic Elt := by
  classical
  intro h
  have hc := h {δ 2, pr 2 3}
  rw [Finset.coe_insert, Finset.coe_singleton] at hc
  let := IsCyclic.commGroup (α := Subgroup.closure ({δ 2, pr 2 3} : Set Elt))
  have ha : δ 2 ∈ Subgroup.closure ({δ 2, pr 2 3} : Set Elt) :=
    Subgroup.subset_closure (by simp)
  have hb : pr 2 3 ∈ Subgroup.closure ({δ 2, pr 2 3} : Set Elt) :=
    Subgroup.subset_closure (by simp)
  have hcomm := congrArg (fun g : Elt => g.v 2) (Subtype.ext_iff.mp (mul_comm ⟨_, ha⟩ ⟨_, hb⟩))
  have hs : sig (pr 2 3).v 2 = -1 := by
    rw [sig_pr, sgn_le le_rfl, sgn_lt (by norm_num)]
    norm_num [inI]
  change (δ 2 * pr 2 3).v 2 = (pr 2 3 * δ 2).v 2 at hcomm
  rw [mul_v, mul_v, Finsupp.add_apply, Finsupp.add_apply, tw_apply, tw_apply, hs, δ, ofEven_v,
    sig_two_smul] at hcomm
  simp [pr] at hcomm

/-- **Dense torsion-free groups that are not locally cyclic.** There is a torsion-free group that is
dense but not locally cyclic. A subgroup $H$ of a group $G$ is isolated if $x^n \in H$ with
$n \ge 1$ implies $x \in H$; $G$ is dense if its only isolated subgroups are $1$ and $G$. $G$ is
locally cyclic if every finitely generated subgroup is cyclic. This answers Kourovka Problem 1.63(a)
positively.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.63 (P. G.
Kontorovich); resolution: S. I. Adian, On some torsion-free groups, Math. USSR-Izv. 5 (1971),
475-484. -/
public theorem existsDenseTorsionFreeNotLocallyCyclic_holds :
    existsDenseTorsionFreeNotLocallyCyclic :=
  ⟨Elt, inferInstance,
    isMulTorsionFree_iff_not_isOfFinOrder.mpr fun a ha hfin => by
      obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
      exact ha (pow_eq_one hn h),
    isDense_elt, not_isLocallyCyclic_elt⟩

end MathlibExt.GroupTheory.DenseTorsionFreeGroupsKourovka1Problem63Wanted

end
