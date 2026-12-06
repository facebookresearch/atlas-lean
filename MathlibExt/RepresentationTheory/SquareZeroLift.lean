/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Lifting a representation through a square-zero extension

* `MetaMathlibExt.SquareZeroLift.exists_lift_of_sq_eq_bot`: for a finite group `H` whose order is
  invertible in a commutative ring `A`, and an ideal `J` with `J ^ 2 = ⊥`, every homomorphism
  `H →* GL n (A ⧸ J)` lifts to `H →* GL n A`.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, §8.6, p. 526.
-/

@[expose] public section

set_option autoImplicit false

open Matrix

namespace MetaMathlibExt.SquareZeroLift

variable {A : Type*} [CommRing A] {J : Ideal A} {n : Type*} [Fintype n] [DecidableEq n]

-- A matrix reduces to `0` modulo `J` exactly when its entries lie in `J`.
theorem mapMatrix_eq_zero_iff {X : Matrix n n A} :
    (Ideal.Quotient.mk J).mapMatrix X = 0 ↔ ∀ i j, X i j ∈ J := by
  constructor
  · intro h i j
    have := congrArg (fun M ↦ M i j) h
    simpa [RingHom.mapMatrix_apply, Ideal.Quotient.eq_zero_iff_mem] using this
  · intro h
    ext i j
    simpa [RingHom.mapMatrix_apply, Ideal.Quotient.eq_zero_iff_mem] using h i j

-- When `J ^ 2 = ⊥`, two matrices with entries in `J` multiply to `0`.
theorem mul_eq_zero_of_mapMatrix (hJ : J ^ 2 = ⊥) {X Y : Matrix n n A}
    (hX : (Ideal.Quotient.mk J).mapMatrix X = 0) (hY : (Ideal.Quotient.mk J).mapMatrix Y = 0) :
    X * Y = 0 := by
  rw [mapMatrix_eq_zero_iff] at hX hY
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have := Ideal.mul_mem_mul (hX i k) (hY k j)
  rwa [← pow_two, hJ, Ideal.mem_bot] at this

-- An invertible matrix modulo a square-zero ideal lifts to an invertible matrix.
theorem exists_lift_GL (hJ : J ^ 2 = ⊥) (g : GL n (A ⧸ J)) :
    ∃ E : GL n A, GeneralLinearGroup.map (Ideal.Quotient.mk J) E = g := by
  have hlift : ∀ M : Matrix n n (A ⧸ J), ∃ M' : Matrix n n A,
      (Ideal.Quotient.mk J).mapMatrix M' = M := fun M ↦
    ⟨M.map (Function.surjInv Ideal.Quotient.mk_surjective), by
      ext i j; simp [RingHom.mapMatrix_apply, Function.surjInv_eq]⟩
  obtain ⟨M, hM⟩ := hlift (g : Matrix n n (A ⧸ J))
  obtain ⟨M', hM'⟩ := hlift ((g⁻¹ : GL n (A ⧸ J)) : Matrix n n (A ⧸ J))
  set N := M * M' - 1 with hNdef
  have hN : (Ideal.Quotient.mk J).mapMatrix N = 0 := by
    rw [hNdef, map_sub, map_mul, hM, hM', map_one, ← GeneralLinearGroup.coe_mul, mul_inv_cancel,
      GeneralLinearGroup.coe_one, sub_self]
  have hNN : N * N = 0 := mul_eq_zero_of_mapMatrix hJ hN hN
  have hMM : M * M' = 1 + N := by rw [hNdef]; abel
  have hinv : M * (M' * (1 - N)) = 1 := by
    rw [← mul_assoc, hMM, add_mul, one_mul, mul_sub N 1 N, mul_one, hNN]
    abel
  refine ⟨⟨M, M' * (1 - N), hinv, mul_eq_one_comm.mp hinv⟩, ?_⟩
  ext : 1
  simpa using hM

/-- **Lifting a representation through a square-zero extension.** Let `H` be a finite group, `A` a
commutative ring in which `|H|` is invertible, and `J` an ideal of `A` with `J ^ 2 = ⊥`. Every
homomorphism `ρ : H →* GL n (A ⧸ J)` lifts to a homomorphism `ρ' : H →* GL n A` whose reduction
modulo `J` is `ρ`.

Deligne and Serre, *Formes modulaires de poids 1*, §8.6, p. 526 ("par un argument standard"). -/
theorem exists_lift_of_sq_eq_bot (hJ : J ^ 2 = ⊥) {H : Type*} [Group H] [Finite H]
    (hH : IsUnit (Nat.card H : A)) (ρ : H →* GL n (A ⧸ J)) :
    ∃ ρ' : H →* GL n A, (GeneralLinearGroup.map (Ideal.Quotient.mk J)).comp ρ' = ρ := by
  have := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card] at hH
  set φ := (Ideal.Quotient.mk J).mapMatrix (m := n) with hφ
  have hsq : ∀ X Y : Matrix n n A, φ X = 0 → φ Y = 0 → X * Y = 0 :=
    fun X Y hX hY ↦ mul_eq_zero_of_mapMatrix hJ hX hY
  choose E hE using fun x ↦ exists_lift_GL hJ (ρ x)
  set e : H → Matrix n n A := fun x ↦ ((E x : GL n A) : Matrix n n A) with he_def
  set ei : H → Matrix n n A := fun x ↦ (((E x)⁻¹ : GL n A) : Matrix n n A) with hei_def
  have hφe : ∀ x, φ (e x) = ((ρ x : GL n (A ⧸ J)) : Matrix n n (A ⧸ J)) := fun x ↦ by
    rw [← hE x]; rfl
  have hφei : ∀ x, φ (ei x) = (((ρ x)⁻¹ : GL n (A ⧸ J)) : Matrix n n (A ⧸ J)) := fun x ↦ by
    rw [← hE x, ← map_inv]; rfl
  have heei : ∀ x, e x * ei x = 1 := fun x ↦ by
    simp only [he_def, hei_def, ← GeneralLinearGroup.coe_mul, mul_inv_cancel,
      GeneralLinearGroup.coe_one]
  have heie : ∀ x, ei x * e x = 1 := fun x ↦ by
    simp only [he_def, hei_def, ← GeneralLinearGroup.coe_mul, inv_mul_cancel,
      GeneralLinearGroup.coe_one]
  -- the defect `f x y` of `e` from being multiplicative
  set f : H → H → Matrix n n A := fun x y ↦ e x * e y * ei (x * y) - 1 with hf_def
  have hf : ∀ x y, φ (f x y) = 0 := fun x y ↦ by
    rw [hf_def]
    simp only [map_sub, map_mul, map_one, hφe, hφei, map_mul ρ, ← GeneralLinearGroup.coe_mul,
      mul_inv_cancel, GeneralLinearGroup.coe_one, sub_self]
  have hff : ∀ x y, e x * e y = (1 + f x y) * e (x * y) := fun x y ↦ by
    rw [hf_def, add_sub_cancel, mul_assoc (e x * e y), heie, mul_one]
  -- products of the form `(1 ± X) (1 ± Y)` with `X Y = 0`
  have hpp : ∀ X Y : Matrix n n A, X * Y = 0 → (1 + X) * (1 + Y) = 1 + X + Y := fun X Y h ↦ by
    rw [add_mul, one_mul, mul_add, mul_one, h]; abel
  have hmp : ∀ X Y : Matrix n n A, X * Y = 0 → (1 - X) * (1 + Y) = 1 - X + Y := fun X Y h ↦ by
    rw [sub_mul, one_mul, mul_add, mul_one, h]; abel
  have hmm : ∀ X Y : Matrix n n A, X * Y = 0 → (1 - X) * (1 - Y) = 1 - X - Y := fun X Y h ↦ by
    rw [sub_mul, one_mul, mul_sub, mul_one, h]; abel
  -- moving `e x` past `1 + X`
  have hcomm : ∀ x (X : Matrix n n A), e x * (1 + X) = (1 + e x * X * ei x) * e x := fun x X ↦ by
    rw [add_mul, one_mul, mul_assoc, mul_assoc, heie, mul_one, mul_add, mul_one]
  have hcomm' : ∀ x (X : Matrix n n A), e x * (1 - X) = (1 - e x * X * ei x) * e x := fun x X ↦ by
    rw [sub_mul, one_mul, mul_assoc, mul_assoc, heie, mul_one, mul_sub, mul_one]
  have hconj : ∀ x (X : Matrix n n A), φ X = 0 → φ (e x * X * ei x) = 0 := fun x X hX ↦ by
    rw [map_mul, map_mul, hX, mul_zero, zero_mul]
  have hcancel : ∀ w (X Y : Matrix n n A), X * e w = Y * e w → X = Y := fun w X Y h ↦ by
    have := congrArg (· * ei w) h
    simpa only [mul_assoc, heei, mul_one] using this
  -- the cocycle identity
  have hcoc : ∀ x y z, f x y + f (x * y) z = e x * f y z * ei x + f x (y * z) := by
    intro x y z
    have h1 : e x * e y * e z = (1 + f x y + f (x * y) z) * e (x * y * z) := by
      rw [hff x y, mul_assoc, hff (x * y) z, ← mul_assoc, hpp _ _ (hsq _ _ (hf x y) (hf _ _))]
    have h2 : e x * e y * e z = (1 + e x * f y z * ei x + f x (y * z)) * e (x * y * z) := by
      rw [mul_assoc, hff y z, ← mul_assoc, hcomm, mul_assoc, hff x (y * z), ← mul_assoc,
        hpp _ _ (hsq _ _ (hconj x _ (hf y z)) (hf _ _)), mul_assoc x y z]
    have := hcancel _ _ _ (h1.symm.trans h2)
    rw [add_assoc, add_assoc] at this
    exact add_left_cancel this
  -- the averaged correction
  set c : A := ((hH.unit⁻¹ : Aˣ) : A) with hc
  set F : H → Matrix n n A := fun x ↦ c • ∑ y, f x y with hF_def
  have hF : ∀ x, φ (F x) = 0 := fun x ↦ by
    have hFx : F x = c • ∑ y, f x y := rfl
    rw [hFx, mapMatrix_eq_zero_iff]
    intro i j
    rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact J.mul_mem_left _ (J.sum_mem fun y _ ↦ (mapMatrix_eq_zero_iff.mp (hf x y)) i j)
  have hcard : ∀ X : Matrix n n A, c • ((Fintype.card H : ℕ) • X) = X := fun X ↦ by
    rw [← Nat.cast_smul_eq_nsmul A, smul_smul, hc, IsUnit.val_inv_mul, one_smul]
  have hstar : ∀ x y, f x y = F x + e x * F y * ei x - F (x * y) := by
    intro x y
    have hsum := Finset.sum_congr rfl fun z (_ : z ∈ Finset.univ) ↦ hcoc x y z
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ← Finset.sum_mul, ← Finset.mul_sum,
      Fintype.sum_equiv (Equiv.mulLeft y) (fun z ↦ f x (y * z)) (fun z ↦ f x z) (fun _ ↦ rfl)]
      at hsum
    have := congrArg (c • ·) hsum
    simp only [smul_add, hcard] at this
    have hgoal : f x y + F (x * y) = e x * F y * ei x + F x := by
      simp only [hF_def, Matrix.mul_smul, Matrix.smul_mul]
      exact this
    rw [eq_sub_iff_add_eq, hgoal, add_comm]
  have hpm : ∀ X Y : Matrix n n A, X * Y = 0 → (1 + X) * (1 - Y) = 1 + X - Y := fun X Y h ↦ by
    rw [add_mul, one_mul, mul_sub, mul_one, h]; abel
  -- the corrected lift
  let ρ' : H → GL n A := fun x ↦
    ⟨(1 - F x) * e x, ei x * (1 + F x),
      by rw [mul_assoc, ← mul_assoc (e x), heei, one_mul,
        hmp _ _ (hsq _ _ (hF x) (hF x)), sub_add_cancel],
      by rw [mul_assoc, ← mul_assoc (1 + F x), hpm _ _ (hsq _ _ (hF x) (hF x)),
        add_sub_cancel_right, one_mul, heie]⟩
  have hρ' : ∀ x, ((ρ' x : GL n A) : Matrix n n A) = (1 - F x) * e x := fun _ ↦ rfl
  have hmul : ∀ x y, ρ' (x * y) = ρ' x * ρ' y := by
    intro x y
    ext : 1
    rw [GeneralLinearGroup.coe_mul, hρ', hρ', hρ']
    have hg : φ (F x + e x * F y * ei x) = 0 := by rw [map_add, hF, hconj x _ (hF y), add_zero]
    symm
    calc (1 - F x) * e x * ((1 - F y) * e y)
        = (1 - F x) * (e x * (1 - F y)) * e y := by simp only [mul_assoc]
      _ = (1 - F x) * ((1 - e x * F y * ei x) * e x) * e y := by rw [hcomm']
      _ = ((1 - F x) * (1 - e x * F y * ei x)) * (e x * e y) := by simp only [mul_assoc]
      _ = (1 - (F x + e x * F y * ei x)) * ((1 + f x y) * e (x * y)) := by
          rw [hmm _ _ (hsq _ _ (hF x) (hconj x _ (hF y))), hff, sub_sub]
      _ = (1 - (F x + e x * F y * ei x) + f x y) * e (x * y) := by
          rw [← mul_assoc, hmp _ _ (hsq _ _ hg (hf x y))]
      _ = (1 - F (x * y)) * e (x * y) := by rw [hstar x y]; congr 1; abel
  refine ⟨MonoidHom.mk' ρ' hmul, ?_⟩
  ext x : 1
  ext : 1
  change φ ((1 - F x) * e x) = _
  rw [map_mul, map_sub, map_one, hF, sub_zero, one_mul, hφe]

end MetaMathlibExt.SquareZeroLift
