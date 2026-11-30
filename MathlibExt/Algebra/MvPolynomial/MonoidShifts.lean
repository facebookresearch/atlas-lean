/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.GroupTheory.GroupAction.Hom

/-!
# Polynomials in the shifts of finitely many unknowns

`MPolynomial.free` identifies assignments to the unshifted unknowns with equivariant ring maps
out of `MvPolynomial (M × Fin n) A` extending a prescribed coefficient map. The shift acts on
coefficients as well as on indeterminates; it is not merely a renaming of variables.

See G. Pogudin, T. Scanlon and M. Wibmer, *Solving difference equations in sequences:
universality and undecidability*, [arXiv:1909.03239v2](https://arxiv.org/abs/1909.03239v2),
§2, Definitions 2.3, 2.6 and 2.10–2.11.
-/

@[expose] public noncomputable section

namespace MPolynomial

open MvPolynomial

/-- The shift by `m` acts on coefficients and multiplies the orbit index on the left. -/
def shift {M : Type*} [Monoid M] (A : Type*) [CommRing A] [MulSemiringAction M A] (n : ℕ) (m : M) :
    MvPolynomial (M × Fin n) A →+* MvPolynomial (M × Fin n) A :=
  eval₂Hom (C.comp (MulSemiringAction.toRingHom M A m)) fun j ↦ X (m * j.1, j.2)

@[simp] theorem shift_C {M A : Type*} [Monoid M] [CommRing A] [MulSemiringAction M A]
    {n : ℕ} (m : M) (a : A) : shift A n m (C a) = C (m • a) :=
  eval₂Hom_C ..

@[simp] theorem shift_X {M A : Type*} [Monoid M] [CommRing A] [MulSemiringAction M A]
    {n : ℕ} (m u : M) (i : Fin n) : shift A n m (X (u, i)) = X (m * u, i) :=
  eval₂Hom_X' ..

@[simp] theorem shift_one {M : Type*} [Monoid M] (A : Type*) [CommRing A]
    [MulSemiringAction M A] (n : ℕ) :
    shift A n (1 : M) = RingHom.id _ := by
  apply ringHom_ext
  · intro a; simp
  · rintro ⟨u, i⟩; simp

theorem shift_mul {M : Type*} [Monoid M] (A : Type*) [CommRing A] [MulSemiringAction M A]
    (n : ℕ) (m u : M) :
    shift A n (m * u) = (shift A n m).comp (shift A n u) := by
  apply ringHom_ext
  · intro a; simp [mul_smul]
  · rintro ⟨v, i⟩; simp [mul_assoc]

/-- The shift action, supplied explicitly rather than as an instance on all polynomials. -/
abbrev shiftAction (M A : Type*) [Monoid M] [CommRing A] [MulSemiringAction M A] (n : ℕ) :
    MulSemiringAction M (MvPolynomial (M × Fin n) A) where
  smul m := shift A n m
  one_smul p := DFunLike.congr_fun (shift_one A n) p
  mul_smul m u p := DFunLike.congr_fun (shift_mul A n m u) p
  smul_zero m := map_zero (shift A n m)
  smul_add m := map_add (shift A n m)
  smul_one m := map_one (shift A n m)
  smul_mul m := map_mul (shift A n m)

attribute [local instance] shiftAction

/-- The inclusion of coefficients is equivariant for the shift action. -/
def coefficient (M A : Type*) [Monoid M] [CommRing A] [MulSemiringAction M A] (n : ℕ) :
    A →+*[M] MvPolynomial (M × Fin n) A :=
  { C with map_smul' := fun m a ↦ (shift_C m a).symm }

/-- Equivariant maps on polynomials whose restriction to constants is `h`. -/
abbrev Extension {M A B : Type*} [Monoid M] [CommRing A] [CommRing B]
    [MulSemiringAction M A] [MulSemiringAction M B]
    (n : ℕ) (h : A →+*[M] B) :=
  { F : MvPolynomial (M × Fin n) A →+*[M] B // ∀ a, F (C a) = h a }

/-- Evaluate each orbit variable `(u, i)` at the translate `u • b i`. -/
def specialize {M A B : Type*} [Monoid M] [CommRing A] [CommRing B]
    [MulSemiringAction M A] [MulSemiringAction M B] {n : ℕ}
    (h : A →+*[M] B) (b : Fin n → B) : Extension n h := by
  let e := eval₂Hom h.toRingHom fun j : M × Fin n ↦ j.1 • b j.2
  refine ⟨{ e with map_smul' := ?_ }, fun a ↦ eval₂Hom_C ..⟩
  intro m p
  change e (shift A n m p) = m • e p
  suffices e.comp (shift A n m) = (MulSemiringAction.toRingHom M B m).comp e from
    DFunLike.congr_fun this p
  apply ringHom_ext
  · intro a
    simp [e]
  · rintro ⟨u, i⟩
    simp [e, mul_smul]

@[simp] theorem specialize_X {M A B : Type*} [Monoid M] [CommRing A] [CommRing B]
    [MulSemiringAction M A] [MulSemiringAction M B] {n : ℕ}
    (h : A →+*[M] B) (b : Fin n → B) (u : M) (i : Fin n) :
    (specialize h b).1 (X (u, i)) = u • b i := eval₂Hom_X' ..

/-- A map on orbit variables is determined by its values at the monoid identity. -/
theorem extension_X {M A B : Type*} [Monoid M] [CommRing A] [CommRing B]
    [MulSemiringAction M A] [MulSemiringAction M B] {n : ℕ}
    (h : A →+*[M] B) (F : Extension n h) (u : M) (i : Fin n) :
    F.1 (X (u, i)) = u • F.1 (X (1, i)) := by
  have he := F.1.map_smul u (X (1, i))
  change F.1 (shift A n u (X (1, i))) = _ at he
  simpa only [shift_X, mul_one] using he

/-- Polynomials in the shifts of `n` unknowns form the free `M`-algebra over `A`:
assigning the unknowns in an `M`-ring `B` is equivalent to giving an equivariant ring map
on `MvPolynomial (M × Fin n) A` extending the specified coefficient map. The inverse reads
the values of the unshifted unknowns, indexed by the identity of `M`. -/
def free {M A B : Type*} [Monoid M] [CommRing A] [CommRing B]
    [MulSemiringAction M A] [MulSemiringAction M B]
    (n : ℕ) (h : A →+*[M] B) : (Fin n → B) ≃ Extension n h where
  toFun := specialize h
  invFun F i := F.1 (X (1, i))
  left_inv b := funext fun i ↦ (specialize_X h b 1 i).trans (one_smul M _)
  right_inv F := by
    apply Subtype.ext
    apply MulSemiringActionHom.ext
    let b := fun i : Fin n ↦ F.1 (X (1, i))
    have eq : (specialize h b).1.toRingHom = F.1.toRingHom := by
      apply ringHom_ext
      · intro a
        exact ((specialize h b).2 a).trans (F.2 a).symm
      · rintro ⟨u, i⟩
        exact (specialize_X h b u i).trans (extension_X h F u i).symm
    exact fun p ↦ DFunLike.congr_fun eq p

/-- An extension sending the unshifted unknowns to `b` must be specialization at `b`. -/
theorem specialize_unique {M A B : Type*} [Monoid M] [CommRing A] [CommRing B]
    [MulSemiringAction M A] [MulSemiringAction M B] {n : ℕ}
    (h : A →+*[M] B) (b : Fin n → B) (F : Extension n h)
    (hb : ∀ i, F.1 (X (1, i)) = b i) : F = specialize h b :=
  (free n h).symm.injective ((funext hb).trans ((free n h).symm_apply_apply b).symm)

@[simp] theorem specialize_C {M A B : Type*} [Monoid M] [CommRing A] [CommRing B]
    [MulSemiringAction M A] [MulSemiringAction M B] {n : ℕ}
    (h : A →+*[M] B) (b : Fin n → B) (a : A) :
    (specialize h b).1 (C a) = h a := (specialize h b).2 a

/-- For the additive monoid of times, a single shift advances the index by one. -/
theorem shift_succ {n : ℕ} {R : Type*} [CommRing R] [MulSemiringAction (Multiplicative ℕ) R]
    (j : ℕ) (i : Fin n) :
    shift R n (Multiplicative.ofAdd 1) (X (Multiplicative.ofAdd j, i)) =
      X (Multiplicative.ofAdd (j + 1), i) := by
  rw [shift_X, Nat.add_comm j 1]
  rfl

@[simp] theorem free_apply {M A B : Type*} [Monoid M] [CommRing A] [CommRing B]
    [MulSemiringAction M A] [MulSemiringAction M B] {n : ℕ}
    (h : A →+*[M] B) (b : Fin n → B) :
    free n h b = specialize h b := rfl

@[simp] theorem free_symm_apply {M A B : Type*} [Monoid M] [CommRing A] [CommRing B]
    [MulSemiringAction M A] [MulSemiringAction M B] {n : ℕ}
    (h : A →+*[M] B) (F : Extension n h) (i : Fin n) :
    (free n h).symm F i = F.1 (X (1, i)) := rfl

end MPolynomial
