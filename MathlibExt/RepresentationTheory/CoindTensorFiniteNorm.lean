/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.CoindTensorNaturality
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierCoinducedLowDegree

/-!
# **The actual coinduction tensor projection commutes with the finite-index trace**

Let \(H\le G\) have finite index. For original \(G\)-representations \(A,B\), tensor
projection, the restriction tensor map and the existing coinduction trace satisfy
\(p\gg\operatorname{Coind}(\sigma)\gg\nu_{A\otimes B}=1_A\otimes\nu_B\).
The proof uses the original right-transversal trace and its given coefficient reader:
\(t^{-1}(t a\otimes F(t))=a\otimes t^{-1}F(t)\).
Every map is the existing adjunction, tensor restriction or coinduction map.
No cup-product projection formula or expected comparison is used as an input.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory
open scoped TensorProduct BigOperators

namespace Rep

universe u
variable {k G : Type u} [CommRing k] [Group G] (H : Subgroup G)
  [H.FiniteIndex] [DecidableRel (QuotientGroup.rightRel H)]

/-- **The original inverse group action cancels the given group action.**
For \(t\in G\) and \(a\in A\), \(t^{-1}(t a)=a\).

Source: derived here. -/
theorem coindTensorProjection_inv_action (A : Rep.{u} k G) (t : G) (a : A) :
    A.ρ t⁻¹ (A.ρ t a) = a := by
  have h : A.ρ t⁻¹ ∘ₗ A.ρ t = LinearMap.id := by
    change A.ρ t⁻¹ * A.ρ t = 1
    rw [← map_mul, inv_mul_cancel, map_one]
  simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
    congrArg (fun m : A →ₗ[k] A => m a) h

/-- **The actual finite-index tensor projection has the original norm reader.**
For \(a\otimes F\), projection followed by the original trace is \(a\otimes\nu_B(F)\),
using any original right transversal \(T\) and the same finite-index counit.

Source: derived here. -/
theorem coindTensorProjection_norm_tmul (A B : Rep.{u} k G) (T : H.RightTransversal)
    (a : A) (f : coind H.subtype (res H.subtype B)) :
    ((coindTensorProjection H A (res H.subtype B) ≫
        coindMap H.subtype (resTensorIso H.subtype A B).hom ≫
        (coindResAdjunction k H).counit.app (A ⊗ B)).hom (a ⊗ₜ[k] f)) =
      a ⊗ₜ[k] ((coindResAdjunction k H).counit.app B).hom f := by
  classical
  letI : Fintype (T : Set G) := @Fintype.ofFinite (T : Set G) T.2.finite_right
  change ((coindResAdjunction k H).counit.app (A ⊗ B)).hom
    ((coindMap H.subtype (resTensorIso H.subtype A B).hom).hom
      ((coindTensorProjection H A (res H.subtype B)).hom (a ⊗ₜ[k] f))) = _
  rw [groupCohomology.coindResCounit_apply_rightTransversal (A ⊗ B) T,
    groupCohomology.coindResCounit_apply_rightTransversal B T, TensorProduct.tmul_sum]
  apply Finset.sum_congr rfl
  intro t _
  change (A ⊗ B).ρ (t : G)⁻¹
    ((resTensorIso H.subtype A B).hom.hom
      (((coindTensorProjection H A (res H.subtype B)).hom (a ⊗ₜ[k] f)).val t)) =
      a ⊗ₜ[k] B.ρ (t : G)⁻¹ (f.val t)
  rw [coindTensorProjection_tmul_apply, resTensorIso_hom_tmul]
  simp only [tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul]
  rw [coindTensorProjection_inv_action]

/-- **The actual coinduction tensor projection satisfies finite-index norm compatibility.**
The original coefficient maps satisfy
\(p\gg\operatorname{Coind}(\sigma)\gg\nu_{A\otimes B}=1_A\otimes\nu_B\),
with any original right transversal \(T\).

Source: derived here. -/
@[reassoc]
theorem coindTensorProjection_norm (A B : Rep.{u} k G) (T : H.RightTransversal) :
    coindTensorProjection H A (res H.subtype B) ≫
        coindMap H.subtype (resTensorIso H.subtype A B).hom ≫
        (coindResAdjunction k H).counit.app (A ⊗ B) =
      𝟙 A ⊗ₘ (coindResAdjunction k H).counit.app B := by
  apply hom_ext
  apply Representation.IntertwiningMap.ext
  apply TensorProduct.ext'
  intro a f
  simpa only [hom_tensorHom, Representation.IntertwiningMap.tensor_apply,
    Representation.IntertwiningMap.id_apply] using coindTensorProjection_norm_tmul H A B T a f

/-- **The original finite-index tensor norm projection is coefficient-natural.**
For \(f:A\to A'\) and \(g:B\to B'\), mapping the two source coefficients and then
projecting/tracing equals projecting/tracing and mapping \(f\otimes g\).

Source: derived here. -/
@[reassoc]
theorem coindTensorProjection_norm_naturality
    {A A' B B' : Rep.{u} k G} (T : H.RightTransversal) (f : A ⟶ A') (g : B ⟶ B') :
    (f ⊗ₘ coindMap H.subtype ((resFunctor H.subtype).map g)) ≫
        coindTensorProjection H A' (res H.subtype B') ≫
        coindMap H.subtype (resTensorIso H.subtype A' B').hom ≫
        (coindResAdjunction k H).counit.app (A' ⊗ B') =
      coindTensorProjection H A (res H.subtype B) ≫
        coindMap H.subtype (resTensorIso H.subtype A B).hom ≫
        (coindResAdjunction k H).counit.app (A ⊗ B) ≫ (f ⊗ₘ g) := by
  have hn := (coindResAdjunction k H).counit_naturality g
  rw [coindTensorProjection_norm H A' B' T]
  have he := congrArg (fun m => m ≫ (f ⊗ₘ g)) (coindTensorProjection_norm H A B T)
  simp only [Category.assoc] at he
  rw [he]
  apply hom_ext
  apply Representation.IntertwiningMap.ext
  apply TensorProduct.ext'
  intro a b
  change f.hom a ⊗ₜ[k] ((coindResAdjunction k H).counit.app B').hom
      ((coindMap H.subtype ((resFunctor H.subtype).map g)).hom b) =
    f.hom a ⊗ₜ[k] g.hom (((coindResAdjunction k H).counit.app B).hom b)
  have hb := congrArg (fun m => m.hom b) hn
  exact congrArg (fun x => f.hom a ⊗ₜ[k] x) hb

end Rep
