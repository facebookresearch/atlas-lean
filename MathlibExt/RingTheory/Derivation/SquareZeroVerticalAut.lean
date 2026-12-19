/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Derivation.ToSquareZero
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Vertical automorphisms of a square-zero extension

The algebra automorphisms fixing the ideal pointwise and inducing the identity on the quotient
are the additive derivations from the quotient into the ideal when the ideal is square-zero.
The quotient acts on the ideal by the native module structure for an annihilated module.
-/

public section

noncomputable section

namespace Ideal

variable {A : Type*} [CommRing A]
variable (R : Type*) [CommRing R] [Algebra R A] (I : Ideal A)

/-- The subgroup fixing the ideal pointwise and inducing the identity on the actual quotient. -/
def verticalAut : Subgroup (A ≃ₐ[R] A) where
  carrier := {f | (Ideal.Quotient.mkₐ R I).comp f.toAlgHom = Ideal.Quotient.mkₐ R I ∧
    ∀ j : I, f j = j}
  one_mem' := ⟨AlgHom.comp_id _, fun _ ↦ rfl⟩
  mul_mem' := by
    rintro f g ⟨hf, hfi⟩ ⟨hg, hgi⟩
    constructor
    · change (Ideal.Quotient.mkₐ R I).comp (f.toAlgHom.comp g.toAlgHom) = _
      rw [← AlgHom.comp_assoc, hf, hg]
    · intro j
      rw [AlgEquiv.mul_apply, hgi, hfi]
  inv_mem' := by
    rintro f ⟨hf, hfi⟩
    constructor
    · apply AlgHom.ext
      intro a
      have ha := AlgHom.congr_fun hf (f.symm a)
      change Ideal.Quotient.mkₐ R I (f (f.symm a)) = Ideal.Quotient.mkₐ R I (f.symm a) at ha
      rw [f.apply_symm_apply] at ha
      exact ha.symm
    · intro j
      apply f.injective
      change f (f.symm j) = f j
      rw [f.apply_symm_apply, hfi]

/-- The two conditions for verticality are literal equations on the algebra map. -/
theorem mem_verticalAut (f : A ≃ₐ[R] A) : f ∈ I.verticalAut R ↔
    (Ideal.Quotient.mkₐ R I).comp f.toAlgHom = Ideal.Quotient.mkₐ R I ∧
      ∀ j : I, f j = j := Iff.rfl

variable (hI : I ^ 2 = ⊥)

include hI in
/-- A square-zero ideal annihilates itself as a module over the original ring. -/
theorem torsionBySquareZero : Module.IsTorsionBySet A I I := by
  intro b a
  apply Subtype.ext
  change a.val * b.val = 0
  have hm := Ideal.mul_mem_mul a.property b.property
  rwa [← pow_two, hI, Ideal.mem_bot] at hm

/-- The native quotient module structure on a square-zero ideal. -/
abbrev squareZeroQuotientModule : Module (A ⧸ I) I := (torsionBySquareZero I hI).module

/-- The quotient action on a representative is multiplication by that representative. -/
theorem squareZeroQuotient_mk_smul (a : A) (j : I) :
    letI := squareZeroQuotientModule I hI
    Ideal.Quotient.mk I a • j = a • j :=
  (torsionBySquareZero I hI).mk_smul a j

/-- Native derivations of the actual quotient, using its canonical action on the ideal. -/
abbrev SquareZeroQuotientDerivation :=
  letI := squareZeroQuotientModule I hI
  Derivation R (A ⧸ I) I

private def diffDeriv (f : I.verticalAut R) : Derivation R A I :=
  derivationToSquareZeroOfLift I hI f.val.toAlgHom (by
    have hf := ((mem_verticalAut R I f.val).mp f.property).1
    rw [hf]
    ext a
    rfl)

private theorem diffDeriv_apply (f : I.verticalAut R) (a : A) :
    (diffDeriv R I hI f a : A) = f.val a - a := by
  unfold diffDeriv
  rw [derivationToSquareZeroOfLift_apply]
  rfl

/-- The difference from the identity descends to a derivation on the actual quotient. -/
def verticalAutDerivation (f : I.verticalAut R) : SquareZeroQuotientDerivation R I hI := by
  letI := squareZeroQuotientModule I hI
  let D := diffDeriv R I hI f
  let L : A ⧸ I →ₗ[R] I := (I.restrictScalars R).liftQ D.toLinearMap (by
    intro a ha
    apply Subtype.ext
    change (diffDeriv R I hI f a).val = (0 : I).val
    rw [Submodule.coe_zero, diffDeriv_apply, ((mem_verticalAut R I f.val).mp f.property).2 ⟨a, ha⟩,
      sub_self])
  refine { toLinearMap := L, map_one_eq_zero' := ?_, leibniz' := ?_ }
  · change D 1 = 0
    exact D.map_one_eq_zero
  · intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul]
    change D (a * b) = Ideal.Quotient.mk I a • D b + Ideal.Quotient.mk I b • D a
    rw [squareZeroQuotient_mk_smul I hI, squareZeroQuotient_mk_smul I hI, D.leibniz]

/-- On a quotient representative, the derivation is literally `f a - a`. -/
@[simp]
theorem verticalAutDerivation_mk (f : I.verticalAut R) (a : A) :
    (verticalAutDerivation R I hI f (Ideal.Quotient.mk I a) : A) = f.val a - a :=
  diffDeriv_apply R I hI f a

private def liftDeriv (D : SquareZeroQuotientDerivation R I hI) : A →ₐ[R] A := by
  letI := squareZeroQuotientModule I hI
  letI : IsScalarTower A (A ⧸ I) I := (torsionBySquareZero I hI).isScalarTower
  exact liftOfDerivationToSquareZero I hI (D.compAlgebraMap A)

private theorem liftDeriv_apply (D : SquareZeroQuotientDerivation R I hI) (a : A) :
    liftDeriv R I hI D a = a + (D (Ideal.Quotient.mk I a)).val := by
  unfold liftDeriv
  rw [liftOfDerivationToSquareZero_apply, add_comm]
  rfl

private theorem liftDeriv_mk (D : SquareZeroQuotientDerivation R I hI) (a : A) :
    Ideal.Quotient.mk I (liftDeriv R I hI D a) = Ideal.Quotient.mk I a := by
  let _ := squareZeroQuotientModule I hI
  let _ : IsScalarTower A (A ⧸ I) I := (torsionBySquareZero I hI).isScalarTower
  exact liftOfDerivationToSquareZero_mk_apply I hI (D.compAlgebraMap A) a

/-- Add the derivation of the quotient class. Subtracting it gives the actual inverse. -/
def verticalAutOfDerivation (D : SquareZeroQuotientDerivation R I hI) : I.verticalAut R := by
  letI := squareZeroQuotientModule I hI
  have hcomp : ∀ E : SquareZeroQuotientDerivation R I hI,
      (liftDeriv R I hI E).comp (liftDeriv R I hI (-E)) = AlgHom.id R A := by
    intro E
    apply AlgHom.ext
    intro a
    change liftDeriv R I hI E (liftDeriv R I hI (-E) a) = a
    rw [liftDeriv_apply, liftDeriv_mk, liftDeriv_apply]
    change a + (-(E (Ideal.Quotient.mk I a)).val) + (E (Ideal.Quotient.mk I a)).val = a
    simp
  let f := AlgEquiv.ofAlgHom (liftDeriv R I hI D) (liftDeriv R I hI (-D))
    (hcomp D) (by simpa only [neg_neg] using hcomp (-D))
  refine ⟨f, (mem_verticalAut R I f).mpr ⟨?_, ?_⟩⟩
  · apply AlgHom.ext
    intro a
    exact liftDeriv_mk R I hI D a
  · intro j
    change liftDeriv R I hI D j = j.val
    rw [liftDeriv_apply, Ideal.Quotient.eq_zero_iff_mem.mpr j.property, map_zero,
      Submodule.coe_zero, add_zero]

/-- The reconstructed algebra automorphism adds the literal quotient derivation. -/
@[simp]
theorem verticalAutOfDerivation_apply (D : SquareZeroQuotientDerivation R I hI) (a : A) :
    (verticalAutOfDerivation R I hI D).val a = a + (D (Ideal.Quotient.mk I a)).val :=
  liftDeriv_apply R I hI D a

/-- The actual vertical automorphism subgroup is the additive group of quotient derivations,
with addition written as multiplication. -/
def verticalAutDerivationEquiv :
    I.verticalAut R ≃* Multiplicative (SquareZeroQuotientDerivation R I hI) := by
  letI := squareZeroQuotientModule I hI
  refine
    { toFun := fun f ↦ Multiplicative.ofAdd (verticalAutDerivation R I hI f)
      invFun := fun D ↦ verticalAutOfDerivation R I hI D.toAdd
      left_inv := ?_, right_inv := ?_, map_mul' := ?_ }
  · intro f
    apply Subtype.ext
    apply AlgEquiv.ext
    intro a
    change (verticalAutOfDerivation R I hI (verticalAutDerivation R I hI f)).val a = _
    rw [verticalAutOfDerivation_apply, verticalAutDerivation_mk]
    abel
  · intro D
    apply Multiplicative.toAdd.injective
    apply Derivation.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply Subtype.ext
    change (verticalAutDerivation R I hI (verticalAutOfDerivation R I hI D.toAdd)
      (Ideal.Quotient.mk I a)).val = _
    rw [verticalAutDerivation_mk, verticalAutOfDerivation_apply, add_sub_cancel_left]
  · intro f g
    apply Multiplicative.toAdd.injective
    apply Derivation.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply Subtype.ext
    change (verticalAutDerivation R I hI (f * g) (Ideal.Quotient.mk I a)).val =
      (verticalAutDerivation R I hI f (Ideal.Quotient.mk I a)).val +
        (verticalAutDerivation R I hI g (Ideal.Quotient.mk I a)).val
    simp only [verticalAutDerivation_mk, Subgroup.coe_mul, AlgEquiv.mul_apply]
    let j := verticalAutDerivation R I hI g (Ideal.Quotient.mk I a)
    have hj : g.val a = a + j.val := by
      change g.val a = a + (verticalAutDerivation R I hI g (Ideal.Quotient.mk I a)).val
      rw [verticalAutDerivation_mk]
      abel
    have hf := ((mem_verticalAut R I f.val).mp f.property).2 j
    rw [hj, map_add, hf]
    abel

/-- The forward equivalence reads the difference on each quotient class. -/
@[simp]
theorem verticalAutDerivationEquiv_apply_mk (f : I.verticalAut R) (a : A) :
    ((verticalAutDerivationEquiv R I hI f).toAdd (Ideal.Quotient.mk I a) : A) = f.val a - a :=
  verticalAutDerivation_mk R I hI f a

/-- The inverse equivalence acts by adding the derivation of the quotient class. -/
@[simp]
theorem verticalAutDerivationEquiv_symm_apply
    (D : SquareZeroQuotientDerivation R I hI) (a : A) :
    ((verticalAutDerivationEquiv R I hI).symm (Multiplicative.ofAdd D)).val a =
      a + (D (Ideal.Quotient.mk I a)).val :=
  verticalAutOfDerivation_apply R I hI D a

end Ideal
