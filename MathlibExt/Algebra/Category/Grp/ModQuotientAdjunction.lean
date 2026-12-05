/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/

module

public import MathlibExt.Algebra.Category.Grp.ModQuotient
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Quotient by multiples is left adjoint to scalar forgetting

For a natural ℓ, let Q_ℓ(A)=A/ℓA with its canonical ZMod(ℓ)-module structure. Every additive map
g:A→U(M) to a ZMod(ℓ)-module kills ℓA and descends uniquely to a linear map Q_ℓ(A)→M. This gives
a natural bijection Hom_{ZMod(ℓ)}(Q_ℓ(A),M)≃Hom_Ab(A,U(M)).

Thus Q_ℓ is left adjoint to the underlying abelian-group functor. It preserves colimits,
including cokernels, giving the right-exact coefficient reduction functor in the same carrier
universe.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace AddCommGrpCat

universe u

/-- The native `ModN` descent of an additive map into a `ZMod ell`-module.
The torsion condition in `ModN.liftEquiv'` follows from the given module structure, including
modulus zero. The descended linear map sends every quotient class `[a]` to `g(a)`. -/
noncomputable def modQuotientDesc (ell : ℕ) {A : AddCommGrpCat.{u}}
    {M : ModuleCat.{u} (ZMod ell)}
    (g : A ⟶ (forget₂ (ModuleCat (ZMod ell)) AddCommGrpCat).obj M) :
    modQuotientObj A ell ⟶ M :=
  ModuleCat.ofHom (ModN.liftEquiv'.symm
    ⟨g.hom, fun x => ZModModule.char_nsmul_eq_zero ell (show M from g x)⟩)

@[simp]
theorem modQuotientDesc_mk (ell : ℕ) {A : AddCommGrpCat.{u}}
    {M : ModuleCat.{u} (ZMod ell)}
    (g : A ⟶ (forget₂ (ModuleCat (ZMod ell)) AddCommGrpCat).obj M)
    (x : A) :
    (modQuotientDesc ell g).hom (modQuotientMk A ell x) = g x := by
  rfl

/-- Let ℓ∈ℕ, A be an abelian group in universe u, and M a ZMod(ℓ)-module with carrier in u. Write
Q_ℓ(A)=A/ℓA and U for the abelian-group forgetful functor. The hom-set equivalence
Hom_{ZMod(ℓ)}(Q_ℓ(A),M)≃Hom_Ab(A,U(M)) sends f to f∘q_A. Its inverse sends g to its quotient
descent ḡ, characterized by ḡ(q_A(a))=g(a). -/
noncomputable def modQuotientHomEquiv (ell : ℕ)
    (A : AddCommGrpCat.{u}) (M : ModuleCat.{u} (ZMod ell)) :
    ((modQuotientFunctor ell).obj A ⟶ M) ≃
      (A ⟶ (forget₂ (ModuleCat (ZMod ell)) AddCommGrpCat).obj M) := by
  let E : (ModN A ell →ₗ[ZMod ell] M) ≃
      {g : A →+ M // ∀ x, ell • g x = 0} := ModN.liftEquiv'
  let T : {g : A →+ M // ∀ x, ell • g x = 0} ≃
      (A ⟶ (forget₂ (ModuleCat (ZMod ell)) AddCommGrpCat).obj M) :=
    { toFun := fun g => AddCommGrpCat.ofHom g.val
      invFun := fun g =>
        ⟨g.hom, fun x => ZModModule.char_nsmul_eq_zero ell (show M from g x)⟩
      left_inv := fun g => Subtype.ext rfl
      right_inv := fun g => by rfl }
  exact ModuleCat.homEquiv.trans (E.trans T)

/-- The categorical quotient hom equivalence sends a linear map to its composite with
Mathlib's native `ModN` projection. The formula includes modulus zero. -/
@[simp]
theorem modQuotientHomEquiv_apply (ell : ℕ)
    (A : AddCommGrpCat.{u}) (M : ModuleCat.{u} (ZMod ell))
    (f : (modQuotientFunctor ell).obj A ⟶ M) :
    modQuotientHomEquiv ell A M f =
      AddCommGrpCat.ofHom (f.hom.toAddMonoidHom.comp (modQuotientMk A ell)) := rfl

/-- The inverse quotient hom equivalence is the native `ModN` descent of an additive map.
The torsion condition is supplied by the target's `ZMod ell`-module structure. -/
@[simp]
theorem modQuotientHomEquiv_symm_apply (ell : ℕ)
    (A : AddCommGrpCat.{u}) (M : ModuleCat.{u} (ZMod ell))
    (g : A ⟶ (forget₂ (ModuleCat (ZMod ell)) AddCommGrpCat).obj M) :
    (modQuotientHomEquiv ell A M).symm g = modQuotientDesc ell g := rfl

/-- For any natural ℓ, Q_ℓ:Ab_u→ModuleCat_u(ZMod(ℓ)), A↦A/ℓA, is left adjoint to the abelian-group
forgetful functor U. The adjunction bijection sends f:Q_ℓ(A)→M to f∘q_A:A→U(M), and sends an
additive g to its unique linear quotient descent. -/
noncomputable def modQuotientAdjunction (ell : ℕ) :
    modQuotientFunctor ell ⊣
      forget₂ (ModuleCat (ZMod ell)) AddCommGrpCat :=
  Adjunction.mkOfHomEquiv
    { homEquiv := modQuotientHomEquiv ell
      homEquiv_naturality_left_symm := by
        intro A' A M f g
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro q
        obtain ⟨x, rfl⟩ := (LinearMap.range (LinearMap.lsmul ℤ A' (ell : ℤ))).mkQ_surjective q
        change (modQuotientDesc ell (f ≫ g)).hom (modQuotientMk A' ell x) =
          (modQuotientDesc ell g).hom (modQuotientMap f ell (modQuotientMk A' ell x))
        rw [modQuotientDesc_mk, modQuotientMap_mk, modQuotientDesc_mk]
        rfl
      homEquiv_naturality_right := by
        intro A M M' f g
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro x
        rfl }

/-- For ℓ∈ℕ, the functor Q_ℓ from abelian groups to ZMod(ℓ)-modules preserves colimits. If c is a
colimit cocone of an abelian-group diagram D, then its image Q_ℓ(c) is a colimit cocone of
Q_ℓ∘D. This follows from the quotient-by-multiples adjunction. -/
noncomputable instance modQuotientFunctor_preservesColimits (ell : ℕ) :
    PreservesColimitsOfSize (modQuotientFunctor ell) :=
  (modQuotientAdjunction ell).leftAdjoint_preservesColimits

end AddCommGrpCat
