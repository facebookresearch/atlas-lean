/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.RegularHomCoinductionCoordinates

/-!
# **The actual regular-Hom representation is trivial-subgroup coinduction**

For every group \(G\) and coefficient representation \(A\), the original coordinate map
\(\ell\mapsto(x\mapsto x\ell([x^{-1}]))\) intertwines the internal-Hom action
\((g\ell)([u])=g\ell([g^{-1}u])\) with the existing right coinduced action.
It therefore gives an actual representation isomorphism
\(\operatorname{Hom}_k(k[G],A)\cong\operatorname{Coind}_{1}^{G}\operatorname{Res}_{1}^{G}A\).
The two original maps are natural in every coefficient morphism, without finiteness.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G]

/-- **The actual regular-Hom/coinduction coordinates intertwine the given actions.**
For \(g\in G\), the original map sends \(g\ell\) to the right translate of its coinduced image.

Source: derived here. -/
theorem regularHomCoindLinearEquiv_intertwines (A : Rep.{u} k G) (g : G) :
    (regularHomCoindLinearEquiv A).toLinearMap ∘ₗ
        ((Rep.ihom (Rep.leftRegular k G)).obj A).ρ g =
      (Rep.coind (⊥ : Subgroup G).subtype (Rep.res (⊥ : Subgroup G).subtype A)).ρ g ∘ₗ
        (regularHomCoindLinearEquiv A).toLinearMap := by
  ext ℓ : 1
  apply Subtype.ext
  funext x
  change (regularHomCoindLinearEquiv A
      (((Rep.ihom (Rep.leftRegular k G)).obj A).ρ g ℓ)).val x =
    (regularHomCoindLinearEquiv A ℓ).val (x * g)
  rw [regularHomCoindLinearEquiv_apply, regularHomCoindLinearEquiv_apply]
  simp only [Rep.ihom_obj_ρ_apply, LinearMap.comp_apply]
  have hP : (Rep.leftRegular k G).ρ g⁻¹ (MonoidAlgebra.single x⁻¹ (1 : k)) =
      MonoidAlgebra.single (g⁻¹ * x⁻¹) (1 : k) := by
    simp [Rep.leftRegular, Rep.ofMulAction, Representation.leftRegular,
      Representation.ofMulAction_single]
  rw [hP]
  have hA : A.ρ x ∘ₗ A.ρ g = A.ρ (x * g) := by
    change A.ρ x * A.ρ g = A.ρ (x * g)
    exact (map_mul A.ρ x g).symm
  simpa only [LinearMap.comp_apply, mul_inv_rev] using
    congrArg (fun m : A →ₗ[k] A => m (ℓ (MonoidAlgebra.single (g⁻¹ * x⁻¹) (1 : k)))) hA

/-- **The actual regular-Hom representation is the existing coinduced representation.**
The isomorphism \(\operatorname{Hom}_k(k[G],A)\cong\operatorname{Coind}_{1}^{G}\operatorname{Res}A\)
uses the earned original coordinate equivalence and the existing representation constructor.

Source: derived here. -/
def regularHomCoindIso (A : Rep.{u} k G) :
    (Rep.ihom (Rep.leftRegular k G)).obj A ≅
      Rep.coind (⊥ : Subgroup G).subtype (Rep.res (⊥ : Subgroup G).subtype A) :=
  Rep.mkIso (.mk (regularHomCoindLinearEquiv A)
    (fun g => regularHomCoindLinearEquiv_intertwines A g))

/-- **The forward actual representation map has the original coinduced reader.**
For \(\ell\), its value at \(x\) is \(x\ell([x^{-1}])\).

Source: derived here. -/
theorem regularHomCoindIso_hom_apply (A : Rep.{u} k G)
    (ℓ : (Rep.ihom (Rep.leftRegular k G)).obj A) (x : G) :
    ((regularHomCoindIso A).hom.hom ℓ).val x =
      A.ρ x (ℓ (MonoidAlgebra.single x⁻¹ (1 : k))) :=
  regularHomCoindLinearEquiv_apply A ℓ x

/-- **The inverse actual representation map has the original generator reader.**
For coinduced \(f\), its inverse sends \([g]\) to \(g f(g^{-1})\).

Source: derived here. -/
theorem regularHomCoindIso_inv_single (A : Rep.{u} k G)
    (f : Rep.coind (⊥ : Subgroup G).subtype (Rep.res (⊥ : Subgroup G).subtype A)) (g : G) :
    (regularHomCoindIso A).inv.hom f (MonoidAlgebra.single g (1 : k)) =
      A.ρ g (f.val g⁻¹) :=
  regularHomCoindLinearEquiv_symm_single A f g

/-- **The actual representation comparison commutes with every coefficient morphism.**
For \(f:A\to B\), internal-Hom postcomposition and existing coinduction postcomposition
commute with the original action-inversion coordinates.

Source: derived here. -/
@[reassoc]
theorem regularHomCoindIso_naturality {A B : Rep.{u} k G} (f : A ⟶ B) :
    (Rep.ihom (Rep.leftRegular k G)).map f ≫ (regularHomCoindIso B).hom =
      (regularHomCoindIso A).hom ≫ Rep.coindMap (⊥ : Subgroup G).subtype
        ((Rep.resFunctor (⊥ : Subgroup G).subtype).map f) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro ℓ
  apply Subtype.ext
  funext x
  change (regularHomCoindLinearEquiv B
      (((Rep.ihom (Rep.leftRegular k G)).map f).hom ℓ)).val x =
    f.hom ((regularHomCoindLinearEquiv A ℓ).val x)
  rw [regularHomCoindLinearEquiv_apply, regularHomCoindLinearEquiv_apply]
  change B.ρ x (f.hom (ℓ (MonoidAlgebra.single x⁻¹ (1 : k)))) =
    f.hom (A.ρ x (ℓ (MonoidAlgebra.single x⁻¹ (1 : k))))
  exact (Rep.hom_comm_apply f x (ℓ (MonoidAlgebra.single x⁻¹ (1 : k)))).symm

/-- **The actual regular-Hom/coinduction comparison is a coefficient natural isomorphism.**
The two existing representation functors are naturally isomorphic for every group \(G\).

Source: derived here. -/
def regularHomCoindNatIso : Rep.ihom (Rep.leftRegular k G) ≅
    Rep.resFunctor (⊥ : Subgroup G).subtype ⋙ Rep.coindFunctor k (⊥ : Subgroup G).subtype :=
  NatIso.ofComponents regularHomCoindIso (fun {A B} f => regularHomCoindIso_naturality f)

end groupCohomology
