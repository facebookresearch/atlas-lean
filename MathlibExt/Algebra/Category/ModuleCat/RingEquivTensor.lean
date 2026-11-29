/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RingEquivTensorUniverse
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-
Contributors: @toskua and Avocado.
-/

/-!
# Monoidal restriction of scalars along a ring equivalence

Let `R,S` be commutative rings and `e : R ≃+* S`. For the restriction-of-scalars functor `F :
ModuleCat S → ModuleCat R`, the balanced tensor comparison is an isomorphism `F(M) ⊗_R F(N) ≅
F(M ⊗_S N)`. It sends `m ⊗_R n` to `m ⊗_S n`, and its inverse sends the same pure tensor back.

This comparison is the lax-monoidal tensor map of `F`. The unit map is also invertible, giving
a monoidal structure on `F`. For a fixed left factor `M`, these isomorphisms form a natural
comparison between restriction followed by tensoring with `F(M)` and tensoring with `M`
followed by restriction.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct

namespace ModuleCat

universe s u

section TensorTransport

variable {R S : Type s} [CommRing R] [CommRing S] (e : R ≃+* S)

/-- Let `R,S : Type s` be commutative rings, `e : R ≃+* S`, and `M,N : ModuleCat.{s} S`. For
`F=ModuleCat.restrictScalars e.toRingHom`, `(RingEquivUniverse.tensorIso.{s, s, s} e M N).hom =
Functor.LaxMonoidal.μ F M N` as maps `F(M) ⊗_R F(N) → F(M ⊗_S N)`. -/
theorem restrictScalarsTensorIsoOfRingEquiv_hom_eq_μ (M N : ModuleCat.{s} S) :
    (RingEquivUniverse.tensorIso.{s, s, s} e M N).hom =
      Functor.LaxMonoidal.μ (ModuleCat.restrictScalars e.toRingHom) M N := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro m n
  exact (RingEquivUniverse.tensorIso_hom_tmul.{s, s, s} e M N m n).trans
    (ModuleCat.restrictScalars_μ_tmul e.toRingHom M N m n).symm

/-- Let `R,S : Type s` be commutative rings and `e : R ≃+* S`. The lax-monoidal unit morphism
`Functor.LaxMonoidal.ε (ModuleCat.restrictScalars e.toRingHom) : R → F(S)` is an isomorphism,
where `R,S` denote the tensor-unit modules and `F` restricts scalars along `e`. -/
theorem restrictScalarsUnitIsIsoOfRingEquiv :
    IsIso (Functor.LaxMonoidal.ε (ModuleCat.restrictScalars e.toRingHom)) := by
  have h : Functor.LaxMonoidal.ε (ModuleCat.restrictScalars e.toRingHom) =
      (ModuleCat.restrictScalarsIsoOfEquiv e).inv := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    exact (ModuleCat.restrictScalars_η e.toRingHom r).trans
      (ModuleCat.restrictScalarsIsoOfEquiv_inv_apply e r).symm
  rw [h]
  infer_instance

/-- Let `R,S : Type s` be commutative rings, `e : R ≃+* S`, and `M,N : ModuleCat.{s} S`. The
lax-monoidal comparison `Functor.LaxMonoidal.μ (ModuleCat.restrictScalars e.toRingHom) M N :
F(M) ⊗_R F(N) → F(M ⊗_S N)` is an isomorphism. -/
theorem restrictScalarsTensorIsIsoOfRingEquiv (M N : ModuleCat.{s} S) :
    IsIso (Functor.LaxMonoidal.μ (ModuleCat.restrictScalars e.toRingHom) M N) := by
  rw [← restrictScalarsTensorIsoOfRingEquiv_hom_eq_μ e M N]
  infer_instance

/-- For commutative rings `R,S : Type s` and a ring equivalence `e : R ≃+* S`, the
restriction-of-scalars functor `F=ModuleCat.restrictScalars e.toRingHom` is monoidal. The
structure uses its lax unit and tensor maps, with inverses supplied by the ring-equivalence
unit and balanced tensor comparisons. -/
@[instance_reducible]
def restrictScalarsMonoidalOfRingEquiv : (ModuleCat.restrictScalars e.toRingHom).Monoidal := by
  let : IsIso (Functor.LaxMonoidal.ε (ModuleCat.restrictScalars e.toRingHom)) :=
    restrictScalarsUnitIsIsoOfRingEquiv e
  let : ∀ M N, IsIso (Functor.LaxMonoidal.μ (ModuleCat.restrictScalars e.toRingHom) M N) :=
    restrictScalarsTensorIsIsoOfRingEquiv e
  exact Functor.Monoidal.ofLaxMonoidal (ModuleCat.restrictScalars e.toRingHom)


end TensorTransport

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Let `R,S : Type u` be commutative rings, `e : R ≃+* S`, `M : ModuleCat.{u} S`, and
`F=restrictScalars e.toRingHom`. There is a natural isomorphism `F ⋙ tensorLeft_R(F(M)) ≅
tensorLeft_S(M) ⋙ F`. At `N`, its component is the ring-equivalence tensor comparison `F(M)
⊗_R F(N) ≅ F(M ⊗_S N)`. -/
def restrictScalarsTensoringLeftIsoOfRingEquiv
    (e : R ≃+* S) (M : ModuleCat.{u} S) :
    restrictScalars e.toRingHom ⋙
        (tensoringLeft (ModuleCat.{u} R)).obj ((restrictScalars e.toRingHom).obj M) ≅
      (tensoringLeft (ModuleCat.{u} S)).obj M ⋙ restrictScalars e.toRingHom := by
  refine NatIso.ofComponents (fun N => RingEquivUniverse.tensorIso.{u, u, u} e M N) ?_
  intro N N' f
  change ((restrictScalars e.toRingHom).obj M ◁ (restrictScalars e.toRingHom).map f) ≫
      (RingEquivUniverse.tensorIso.{u, u, u} e M N').hom =
    (RingEquivUniverse.tensorIso.{u, u, u} e M N).hom ≫
      (restrictScalars e.toRingHom).map (M ◁ f)
  rw [restrictScalarsTensorIsoOfRingEquiv_hom_eq_μ,
    restrictScalarsTensorIsoOfRingEquiv_hom_eq_μ]
  exact μ_natural_right (restrictScalars e.toRingHom) M f

end ModuleCat
