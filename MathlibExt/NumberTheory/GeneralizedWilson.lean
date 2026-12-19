/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Gauss's generalization of Wilson's theorem

This file proves `ZMod.prod_reduced_residues`: the product of all reduced residues modulo
$n\ge2$ is $-1$ for $n=2,4,p^e,2p^e$ with $p$ an odd prime, and $1$ otherwise. In the cyclic
case inverse pairs leave $-1$. For the remaining moduli the Chinese remainder theorem and the
decomposition of the units modulo a power of two reduce to a direct product of two finite
abelian groups of even order, whose total product is $1$.

## References

* J. B. Cosgrave and K. Dilcher, *An Introduction to Gauss Factorials*, American
  Mathematical Monthly 118 (2011), §2, Theorem 1 and (2.1), p. 814.
-/

namespace ZMod
open Finset

section Products

variable {G H : Type*} [CommGroup G] [CommGroup H] [Fintype G] [Fintype H]

private lemma all_prod_inv (G : Type*) [CommGroup G] [Fintype G] :
    (∏ x : G, x)⁻¹ = ∏ x : G, x := by
  rw [← prod_inv_distrib]
  exact Equiv.prod_comp (Equiv.inv G) id

omit [CommGroup H] in
private lemma all_prod_even (h : Even (Fintype.card H)) : (∏ x : G, x) ^ Fintype.card H = 1 := by
  obtain ⟨k, hk⟩ := h
  have hs : (∏ x : G, x) ^ 2 = 1 := by
    rw [sq]; nth_rw 1 [← all_prod_inv G]; exact inv_mul_cancel _
  rw [hk, ← two_mul, pow_mul, hs, one_pow]

private lemma all_prod_equiv (e : G ≃* H) : e (∏ x : G, x) = ∏ y : H, y := by
  rw [map_prod]
  exact e.toEquiv.prod_comp id

private lemma prod_one_transport (e : G ≃* H) (h : (∏ y : H, y) = 1) : (∏ x : G, x) = 1 := by
  apply e.injective
  rw [all_prod_equiv, h, map_one]

private lemma even_factors (hG : Even (Fintype.card G)) (hH : Even (Fintype.card H)) :
    (∏ x : G × H, x) = 1 := by
  ext
  · change (MonoidHom.fst G H) _ = 1
    rw [map_prod, Fintype.prod_prod_type]
    simpa [← prod_pow] using all_prod_even (G := G) hH
  · change (MonoidHom.snd G H) _ = 1
    rw [map_prod, Fintype.prod_prod_type_right]
    simpa [← prod_pow] using all_prod_even (G := H) hG

private lemma cyclic_or_prod_transport (e : G ≃* H) (h : IsCyclic H ∨ (∏ y : H, y) = 1) :
    IsCyclic G ∨ (∏ x : G, x) = 1 := h.imp e.isCyclic.mpr (prod_one_transport e)

end Products

private lemma cyclic_or_prod_one (n : ℕ) : ∀ [NeZero n],
    IsCyclic (ZMod n)ˣ ∨ (∏ u : (ZMod n)ˣ, u) = 1 := by
  classical
  induction n using Nat.recOnPrimeCoprime with
  | zero => intro h; exact (h.out rfl).elim
  | prime_pow p n hp =>
    intro hn
    by_cases hp2 : p = 2
    · subst p
      by_cases h : n ≤ 2
      · exact Or.inl ((isCyclic_units_two_pow_iff n).2 h)
      right
      let A := Subgroup.zpowers (unitFive : (ZMod (2 ^ n))ˣ)
      let B := Subgroup.zpowers (-1 : (ZMod (2 ^ n))ˣ)
      let f : A × B →* (ZMod (2 ^ n))ˣ := A.subtype.coprod B.subtype
      let e := MulEquiv.ofBijective f (isComplement'_zpowers_unitFive_neg_one n)
      have ha : Even (Fintype.card A) := by
        rw [Fintype.card_zpowers, orderOf_unitFive]
        exact even_two.pow_of_ne_zero (by omega)
      have hb : Even (Fintype.card B) := by
        have hn3 : 3 ≤ n := by omega
        have hlt : 2 < 2 ^ n := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hn3; omega
        have : Nontrivial (ZMod (2 ^ n)) := nontrivial_iff.mpr (by omega)
        rw [Fintype.card_zpowers, Units.orderOf_neg_one, ringChar_zmod_n]
        simp [hlt.ne', even_two]
      exact prod_one_transport e.symm (even_factors ha hb)
    · exact Or.inl (isCyclic_units_of_prime_pow p hp hp2 n)
  | coprime a b ha hb hab ihA ihB =>
    intro hn
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    let e := (Units.mapEquiv (chineseRemainder hab).toMulEquiv).trans .prodUnits
    apply cyclic_or_prod_transport e
    rcases eq_or_ne a 2 with rfl | ha2
    · exact cyclic_or_prod_transport MulEquiv.uniqueProd ihB
    rcases eq_or_ne b 2 with rfl | hb2
    · exact cyclic_or_prod_transport MulEquiv.prodUnique ihA
    right
    apply even_factors <;> rw [card_units_eq_totient] <;> exact Nat.totient_even (by omega)

private lemma cyclic_prod {n : ℕ} [NeZero n] (hn : 2 ≤ n) [IsCyclic (ZMod n)ˣ] :
    (∏ u : (ZMod n)ˣ, u) = -1 := by
  classical
  rcases eq_or_ne n 2 with rfl | hn2
  · exact Subsingleton.elim _ _
  let G := (ZMod n)ˣ
  have hneg : (-1 : G) ≠ 1 := by
    intro h
    have e : (-1 : ZMod n) = 1 := congrArg Units.val h
    rcases neg_one_eq_one_iff.mp e with h1 | h2 <;> omega
  have hroot (u : G) (hu : u⁻¹ = u) : u = 1 ∨ u = -1 := by
    by_contra! h
    have hin : ({1, -1, u} : Finset G) ⊆ univ.filter (fun v => v ^ 2 = 1) := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · simp
      · simp
      · simp [sq, ← inv_eq_iff_mul_eq_one.mp hu]
    have hb := (card_le_card hin).trans (IsCyclic.card_pow_eq_one_le (α := G) (by decide : 0 < 2))
    simp [h.1.symm, h.2.symm, hneg.symm] at hb
  have hrest : (∏ u ∈ (univ : Finset G).erase (-1), u) = 1 := by
    apply prod_involution (fun u _ => u⁻¹) (by simp)
    · intro u hu hne he
      exact (hroot u he).elim hne (ne_of_mem_erase hu)
    · simp
    · intro u hu
      apply mem_erase.mpr
      refine ⟨fun he => (ne_of_mem_erase hu) ?_, mem_univ _⟩
      simpa using congrArg Inv.inv he
  rw [← insert_erase (mem_univ (-1 : G)), prod_insert (notMem_erase _ _), hrest, mul_one]

open scoped Classical in
/-- **Gauss's generalized Wilson theorem.** For every integer $n\ge2$, the product of all
$1\le a<n$ coprime to $n$ is congruent to $-1$ modulo $n$ when $n=2,4,p^e$ or $2p^e$
with $p$ an odd prime and $e\ge1$, and to $1$ modulo $n$ otherwise.

Source: J. B. Cosgrave and K. Dilcher, *An Introduction to Gauss Factorials*, American
Mathematical Monthly 118 (2011), no. 9, §2, Theorem 1, equation (2.1), p. 814. -/
public theorem prod_reduced_residues (n : ℕ) (hn : 2 ≤ n) :
    (∏ a ∈ (Ico 1 n).filter (fun a => a.Coprime n), (a : ZMod n)) =
      if n = 2 ∨ n = 4 ∨ ∃ p e : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ e ∧ (n = p ^ e ∨ n = 2 * p ^ e)
        then -1 else 1 := by
  classical
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := nontrivial_iff.mpr (by omega)
  have hprod : (∏ u : (ZMod n)ˣ, (u : ZMod n)) = ∏ a ∈ (Ico 1 n).filter
      (fun a => a.Coprime n), (a : ZMod n) := by
    apply prod_bij (fun (u : (ZMod n)ˣ) _ => (u : ZMod n).val)
    · intro u _
      have hc := val_coe_unit_coprime u
      have h0 : (u : ZMod n).val ≠ 0 := by
        intro h; exact u.ne_zero (val_injective n (h.trans val_zero.symm))
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, val_lt _⟩, hc⟩
    · exact fun _ _ _ _ h => Units.ext (val_injective n h)
    · intro a ha
      obtain ⟨hi, hc⟩ := mem_filter.mp ha
      exact ⟨unitOfCoprime a hc, mem_univ _, val_natCast_of_lt (mem_Ico.mp hi).2⟩
    · intro u _; simp
  rw [← hprod]
  change (∏ u : (ZMod n)ˣ, (Units.coeHom (ZMod n)) u) = _
  rw [← map_prod (Units.coeHom (ZMod n)) (fun u => u) univ]
  have hcyc := isCyclic_units_iff n
  simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, false_or] at hcyc
  split_ifs with h
  · have := hcyc.mpr h
    rw [cyclic_prod hn]; rfl
  · rw [(cyclic_or_prod_one n).resolve_left (fun c => h (hcyc.mp c))]; rfl

end ZMod
