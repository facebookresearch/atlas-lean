/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.GroupTheory.Index

/-!
# Counting power fibers by multiplicative characters

## References

* Harvard Math 124, *Homogenous Forms over finite fields*, lecture of 29 November 2012,
  §4, pp. 1–2 and §5.1, p. 3, display before Corollary 3
  (<https://abel.math.harvard.edu/archive/math124_2012/Twenty.third.lecture.Homogenous.Forms.pdf>).
-/

open Finset MulChar

/-- **Character value with trivial character extended by one.** On a field, evaluate a
multiplicative character as usual except that the trivial character has value $1$ even at zero.

Source: Harvard Math 124, *Homogenous Forms over finite fields*, lecture of 29 November 2012,
§5.1, p. 3 (uses this convention for complex-valued characters of a finite field); the
definition for an arbitrary field and coefficient ring is introduced here. -/
@[expose] public noncomputable def MulChar.jacobiValue {K S : Type*} [Field K] [CommRing S]
    (χ : MulChar K S) (a : K) : S := by classical exact if χ = 1 then 1 else χ a

namespace FiniteField

variable {F R : Type*} [Field F] [Finite F] [CommRing R] [IsDomain R]
  [HasEnoughRootsOfUnity R (Monoid.exponent Fˣ)]

private noncomputable abbrev dualPowers (n : ℕ) :=
  (subgroupOrderIsoSubgroupMulChar F R (powMonoidHom (α := Fˣ) n).range).ofDual

omit [IsDomain R] in
private theorem mem_dualPowers {n : ℕ} (χ : MulChar F R) :
    χ ∈ dualPowers (F := F) (R := R) n ↔ χ ^ n = 1 := by
  rw [dualPowers, mem_subgroupOrderIsoSubgroupMulChar_iff]
  constructor
  · intro h
    refine MulChar.ext fun u ↦ ?_
    simpa [MulChar.pow_apply_coe, ← map_pow] using h (u ^ n) ⟨u, rfl⟩
  · rintro h _ ⟨u, rfl⟩
    have he := DFunLike.congr_fun h (u : F)
    simpa [powMonoidHom_apply, MulChar.pow_apply_coe] using he

private lemma units_fiber (n : ℕ) (u : Fˣ) :
    (Nat.card {x : Fˣ // x ^ n = u} : R) = ∑ᶠ χ : {χ : MulChar F R // χ ^ n = 1}, χ.val u := by
  classical
  let H := (powMonoidHom (α := Fˣ) n).range
  let X := dualPowers (F := F) (R := R) n
  let D := subgroupOrderIsoSubgroupMulChar F R
  let e : X ≃ {χ : MulChar F R // χ ^ n = 1} := Equiv.subtypeEquivRight mem_dualPowers
  let := Fintype.ofFinite X
  let := Fintype.ofEquiv X e
  rw [finsum_eq_sum_of_fintype, ← e.sum_comp]
  change _ = ∑ χ : X, χ.val (u : F)
  by_cases hu : u ∈ H
  · obtain ⟨v, hv⟩ := hu
    have heq (χ : X) : χ.val (u : F) = 1 :=
      (mem_subgroupOrderIsoSubgroupMulChar_iff.mp χ.prop) u ⟨v, hv⟩
    simp_rw [heq, sum_const, card_univ, nsmul_one, Fintype.card_eq_nat_card]
    congr 1
    calc
      _ = Nat.card (powMonoidHom (α := Fˣ) n).ker := by
        rw [← hv]
        exact Nat.card_congr ((powMonoidHom (α := Fˣ) n).fiberEquivKer v)
      _ = Nat.card X := by
        rw [show Nat.card X = Nat.card (Fˣ ⧸ H) from card_subgroupOrderIsoSubgroupMulChar,
          ← Subgroup.index_eq_card, Subgroup.index_range]
  · have hempty : IsEmpty {x : Fˣ // x ^ n = u} := ⟨fun x ↦ hu ⟨x.val, x.prop⟩⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    have hne : ∃ χ : X, χ.val (u : F) ≠ 1 := by
      by_contra! h
      apply hu
      have hh := (mem_subgroupOrderIsoSubgroupMulChar_symm_iff (R := R) (X := X) (m := u)).mpr
        (fun χ hχ ↦ h ⟨χ, hχ⟩)
      simpa [X, dualPowers, H] using hh
    obtain ⟨η, hη⟩ := hne
    have he : η.val (u : F) * (∑ χ : X, χ.val (u : F)) = ∑ χ : X, χ.val (u : F) := by
      rw [mul_sum]
      exact Equiv.sum_comp (Equiv.mulLeft η) (fun χ : X ↦ χ.val (u : F))
    by_contra hne
    exact hη ((mul_eq_right₀ (Ne.symm hne)).mp he)

open Classical in
private theorem card_pow_fiber_aux (R : Type*) [CommRing R] [IsDomain R]
    [HasEnoughRootsOfUnity R (Monoid.exponent Fˣ)] {n : ℕ} (hn : n ≠ 0) (a : F) :
    (Nat.card {x : F // x ^ n = a} : R) =
      if a = 0 then 1 else ∑ᶠ χ : {χ : MulChar F R // χ ^ n = 1}, χ.val a := by
  split_ifs with ha
  · subst a
    have : Unique {x : F // x ^ n = 0} :=
      ⟨⟨⟨0, zero_pow hn⟩⟩, fun x ↦ Subtype.ext <| (pow_eq_zero_iff hn).mp x.prop⟩
    rw [Nat.card_unique, Nat.cast_one]
  · let u := Units.mk0 a ha
    let e : {x : F // x ^ n = a} ≃ {x : Fˣ // x ^ n = u} :=
      { toFun := fun x ↦ ⟨Units.mk0 x.val (fun h ↦ ha (by rw [← x.prop, h, zero_pow hn])),
          Units.ext x.prop⟩
        invFun := fun x ↦ ⟨x.val.val, congrArg Units.val x.prop⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ by ext; rfl }
    rw [Nat.card_congr e]
    exact units_fiber n u

/-- **Counting roots by characters.** Let $F$ be a finite field, $n$ a positive integer, and
$R$ an integral domain containing a primitive root of unity of order the exponent of $F^\times$.
For every $a\in F$, the number of solutions in $F$ of $x^n=a$, viewed in $R$, equals the sum of
$\chi(a)$ over the $R$-valued multiplicative characters satisfying $\chi^n=1$. At zero the
trivial character has value one and the other characters have value zero.

Source: Harvard Math 124, *Homogenous Forms over finite fields*, lecture of 29 November 2012,
§5.1, p. 3 (states the complex case for $n\mid |F|-1$); the source does not state the arbitrary
positive exponent or the integral-domain version. -/
public theorem card_pow_fiber_eq_sum_mulChar (R : Type*) [CommRing R] [IsDomain R]
    [HasEnoughRootsOfUnity R (Monoid.exponent Fˣ)] {n : ℕ} (hn : n ≠ 0) (a : F) :
    (Nat.card {x : F // x ^ n = a} : R) =
      ∑ᶠ χ : {χ : MulChar F R // χ ^ n = 1}, χ.val.jacobiValue a := by
  classical
  let T := {χ : MulChar F R // χ ^ n = 1}
  let := Fintype.ofFinite T
  rw [card_pow_fiber_aux R hn]
  simp only [finsum_eq_sum_of_fintype]
  split_ifs with ha
  · subst a
    let t : T := ⟨1, one_pow _⟩
    symm
    rw [sum_eq_single t]
    · simp [t, MulChar.jacobiValue]
    · intro j _ hj
      have hne : j.val ≠ 1 := fun h ↦ hj (Subtype.ext h)
      simp [MulChar.jacobiValue, hne]
    · simp
  · refine sum_congr rfl fun χ _ ↦ ?_
    by_cases ht : χ.val = 1
    · simp [MulChar.jacobiValue, ht, MulChar.one_apply (isUnit_iff_ne_zero.mpr ha)]
    · simp [MulChar.jacobiValue, ht]

end FiniteField
