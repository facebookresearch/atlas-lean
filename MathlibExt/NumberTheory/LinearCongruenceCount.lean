/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

/-!
# Counting solutions of a linear congruence

Let `a : Fin m → ℤ` with `m ≥ 1`, and let `e ∣ d` (`0 < e`) be the gcd of the `a i` with `d`, in the
form `e ∣ a i` together with a Bézout relation `∑ i, a i u i ≡ e (mod d)`. Then for every `b`, the
congruence `∑ i, a i x i ≡ e b (mod d)` has exactly `e · d^(m-1)` solutions `x ∈ (ℤ/d)^m`.

## Main declarations

* `ZMod.card_filter_sum_mul_eq_mul_val`
-/

@[expose] public section

open Finset

private noncomputable def linearForm {d : ℕ} {m : ℕ} (a : Fin m → ZMod d) :
    (Fin m → ZMod d) →+ ZMod d where
  toFun x := ∑ i : Fin m, a i * x i
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]

private lemma card_fiber_eq_card_ker {G H : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [DecidableEq H]
    (f : G →+ H) (y : H) (hy : y ∈ Set.range f) :
    (Finset.univ.filter (fun x => f x = y)).card = Fintype.card f.ker := by
  obtain ⟨a, rfl⟩ := hy
  have h_card_filter : (Finset.univ.filter (fun x => f x = f a)).card =
      Fintype.card {x : G // f x = f a} := by
    rw [← Fintype.card_subtype]
  rw [h_card_filter]
  apply Fintype.card_congr
  calc {x : G // f x = f a}
      _ ≃ ↑(f ⁻¹' {f a}) := Equiv.subtypeEquivProp (by ext x; simp [Set.mem_preimage])
      _ ≃ f.ker := AddMonoidHom.fiberEquivKer f a

private lemma pow_eq_div_mul {d e m : ℕ} (he_d : e ∣ d) (he_pos : 0 < e) (hm : 0 < m) :
    d ^ m = (d / e) * (e * d ^ (m - 1)) := by
  obtain ⟨k, hk⟩ := he_d
  subst hk
  rw [Nat.mul_div_cancel_left _ he_pos]
  cases m with
  | zero => omega
  | succ n =>
    simp only [Nat.succ_sub_one, pow_succ]
    rw [show (e * k) ^ n * (e * k) = (e * k) * (e * k) ^ n from Nat.mul_comm _ _]
    rw [show e * k = k * e from Nat.mul_comm e k]
    rw [Nat.mul_assoc]

private lemma card_ker_linearForm {d m : ℕ} [NeZero d] (hd : 2 ≤ d) (hm : 0 < m)
    (a : Fin m → ZMod d) (e : ℕ)
    (he_pos : 0 < e)
    (he_d : e ∣ d)
    (hrange : Fintype.card (linearForm a).range = d / e) :
    Fintype.card (linearForm a).ker = e * d ^ (m - 1) := by
  have hd_pos : 0 < d := by omega
  have hcard_G : Fintype.card (Fin m → ZMod d) = d ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card d]
  have h_quotient_card : Fintype.card ((Fin m → ZMod d) ⧸ (linearForm a).ker) =
      Fintype.card (linearForm a).range :=
    Fintype.card_congr (QuotientAddGroup.quotientKerEquivRange (linearForm a)).toEquiv
  have h_lagrange := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      (linearForm a).ker
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h_lagrange
  rw [h_quotient_card, hrange, hcard_G] at h_lagrange
  have h_de_pos : 0 < d / e := Nat.div_pos (Nat.le_of_dvd hd_pos he_d) he_pos
  have key := pow_eq_div_mul he_d he_pos hm
  have h_eq : (d / e) * Fintype.card (linearForm a).ker = (d / e) * (e * d ^ (m - 1)) := by
    omega
  exact Nat.eq_of_mul_eq_mul_left h_de_pos h_eq

private lemma addOrderOf_cast_in_zmod {d e : ℕ} [NeZero d] (he_d : e ∣ d) :
    addOrderOf (e : ZMod d) = d / e := by
  rw [ZMod.addOrderOf_coe e (NeZero.ne d)]
  congr 1
  exact Nat.gcd_eq_right he_d

private lemma card_zmultiples_of_dvd {d e : ℕ} [NeZero d] (he_d : e ∣ d) :
    Fintype.card (AddSubgroup.zmultiples (e : ZMod d)) = d / e := by
  rw [Fintype.card_zmultiples]
  exact addOrderOf_cast_in_zmod he_d

private lemma mul_mem_zmultiples_zmod {d : ℕ} [NeZero d] (e : ℕ) (c : ZMod d) :
    (e : ZMod d) * c ∈ AddSubgroup.zmultiples (e : ZMod d) := by
  rw [AddSubgroup.mem_zmultiples_iff]
  refine ⟨(c.val : ℤ), ?_⟩
  rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_val, ZMod.cast_id']
  exact (mul_comm _ _).symm

private lemma range_le_zmultiples {d m : ℕ} [NeZero d] (a : Fin m → ZMod d) (e : ℕ)
    (he_a : ∀ i, (e : ZMod d) ∣ a i) :
    (linearForm a).range ≤ AddSubgroup.zmultiples (e : ZMod d) := by
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  simp only [linearForm, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  apply AddSubgroup.sum_mem
  intro i _
  obtain ⟨b, hb⟩ := he_a i
  rw [hb, mul_assoc]
  exact mul_mem_zmultiples_zmod e (b * x i)

private lemma range_eq_zmultiples {d m : ℕ} [NeZero d]
    (a : Fin m → ZMod d) (e : ℕ)
    (he_a : ∀ i, (e : ZMod d) ∣ a i)
    (hbezout : (e : ZMod d) ∈ Set.range (linearForm a)) :
    (linearForm a).range = AddSubgroup.zmultiples (e : ZMod d) := by
  apply le_antisymm (range_le_zmultiples a e he_a)
  exact AddSubgroup.zmultiples_le.mpr hbezout

private lemma range_card_linearForm {d m : ℕ} [NeZero d]
    (a : Fin m → ZMod d) (e : ℕ)
    (he_d : e ∣ d) (he_a : ∀ i, (e : ZMod d) ∣ a i)
    (hbezout : (e : ZMod d) ∈ Set.range (linearForm a)) :
    Fintype.card (linearForm a).range = d / e := by
  have h := range_eq_zmultiples a e he_a hbezout
  have : Fintype.card (linearForm a).range =
      Fintype.card (AddSubgroup.zmultiples (e : ZMod d)) :=
    Fintype.card_congr (Equiv.subtypeEquivProp (by simp [h]))
  rw [this]
  exact card_zmultiples_of_dvd he_d

private lemma eb_mem_range {d m : ℕ} [NeZero d]
    (a : Fin m → ZMod d) (e : ℕ)
    (he_a : ∀ i, (e : ZMod d) ∣ a i)
    (b : ZMod (d / e))
    (hbezout : (e : ZMod d) ∈ Set.range (linearForm a)) :
    ((e : ZMod d) * (b.val : ZMod d)) ∈ Set.range (linearForm a) := by
  have h_range := range_eq_zmultiples a e he_a hbezout
  have h_mem : (e : ZMod d) * (b.val : ZMod d) ∈
      (AddSubgroup.zmultiples (e : ZMod d) : Set (ZMod d)) :=
    mul_mem_zmultiples_zmod e (b.val : ZMod d)
  rw [← h_range] at h_mem
  exact h_mem

namespace ZMod

/-- For `2 ≤ d` and `0 < m`, if `e ∣ d`, `e ∣ a i` and `e = ∑ i, a i u i` in `ℤ/d`,
then for every `b : ℤ/(d/e)` the congruence `∑ i, a i x i = e b` in `ℤ/d` has
exactly `e · d^(m-1)` solutions. -/
theorem card_filter_sum_mul_eq_mul_val {d m : ℕ} [NeZero d] (hd : 2 ≤ d) (hm : 0 < m)
    (a : Fin m → ℤ) (e : ℕ)
    (he_pos : 0 < e)
    (he_d : e ∣ d) (he_a : ∀ i, (e : ℤ) ∣ a i)
    (b : ZMod (d / e))
    (hbezout : ∃ u : Fin m → ZMod d, ∑ i, ((a i : ℤ) : ZMod d) * u i = ((e : ℕ) : ZMod d)) :
    (Finset.univ.filter (fun x : Fin m → ZMod d =>
      ∑ i : Fin m, ((a i : ℤ) : ZMod d) * x i = ((e * b.val : ℕ) : ZMod d))).card =
      e * d ^ (m - 1) := by
  let a' : Fin m → ZMod d := fun i => ((a i : ℤ) : ZMod d)
  have h_sum_eq : ∀ x : Fin m → ZMod d,
      ∑ i : Fin m, ((a i : ℤ) : ZMod d) * x i = linearForm a' x := by
    intro x
    rfl
  have h_rhs_eq : ((e * b.val : ℕ) : ZMod d) = (e : ZMod d) * (b.val : ZMod d) := by
    push_cast
    ring
  have he_a' : ∀ i, (e : ZMod d) ∣ a' i := by
    intro i
    obtain ⟨k, hk⟩ := he_a i
    exact ⟨(k : ZMod d), by simp [a', hk, Int.cast_mul, Int.cast_natCast]⟩
  have hbezout' : (e : ZMod d) ∈ Set.range (linearForm a') := by
    obtain ⟨u, hu⟩ := hbezout
    exact ⟨u, by rw [← h_sum_eq u]; exact hu⟩
  have h_filter_eq : (Finset.univ.filter (fun x : Fin m → ZMod d =>
      ∑ i : Fin m, ((a i : ℤ) : ZMod d) * x i = ((e * b.val : ℕ) : ZMod d))) =
      (Finset.univ.filter (fun x : Fin m → ZMod d =>
      linearForm a' x = (e : ZMod d) * (b.val : ZMod d))) := by
    congr 1
    ext x
    exact ⟨fun h => by rw [h_sum_eq] at h; exact h.trans h_rhs_eq,
           fun h => by rw [h_sum_eq]; exact h.trans h_rhs_eq.symm⟩
  rw [h_filter_eq]
  have h_in_range := eb_mem_range a' e he_a' b hbezout'
  rw [card_fiber_eq_card_ker _ _ h_in_range]
  exact card_ker_linearForm hd hm a' e he_pos he_d
    (range_card_linearForm a' e he_d he_a' hbezout')

end ZMod
