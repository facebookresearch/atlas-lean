/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Rep.InvariantsRingFunctor
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Global Ring invariants and the trivial-representation adjunction

For a ring $R$ and an arbitrary group $G$, the existing trivial-representation
functor is left adjoint to the kernel-intersection global-invariants functor.
The unit equips every vector with its trivial-action fixed witness, and the
counit is the original invariant submodule inclusion. Both directions of the
adjunction preserve the original coefficient maps and vectors.

Source: derived here.
-/

@[expose] public section

universe w u v

namespace Rep

open CategoryTheory Representation

noncomputable section

variable {R : Type u} [Ring R] {G : Type v} [Group G]

/-- **The global Ring unit is the original trivial-action vector.** For any
$R$-module $V$, every vector of $V_{\mathrm{triv}}$ is fixed by $G$, giving
$\eta_V:V\to(V_{\mathrm{triv}})^G$, naturally in $V$.

Source: derived here. -/
def globalInvariantsRingUnit :
    𝟭 (ModuleCat.{w} R) ⟶ trivialFunctor R G ⋙ invariantsRingFunctor R G where
  app V := ModuleCat.ofHom ((LinearMap.id : V →ₗ[R] V).codRestrict
    (invariantsRing ((trivialFunctor R G).obj V).ρ) (by
      intro v
      apply (mem_invariantsRing _ _).2
      intro g
      exact Representation.isTrivial_apply _ g v))
  naturality {V W} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rfl

/-- **The global Ring counit is the original invariant inclusion.** For
$A\in\operatorname{Rep}_R(G)$, the map $(A^G)_{\mathrm{triv}}\to A$ is the
actual fixed-point submodule inclusion, naturally in coefficient maps.

Source: derived here. -/
def globalInvariantsRingCounit :
    invariantsRingFunctor R G ⋙ trivialFunctor R G ⟶ 𝟭 (Rep.{w} R G) where
  app A := ofHom ⟨(invariantsRing A.ρ).subtype, fun g => by
    apply LinearMap.ext
    intro a
    exact ((mem_invariantsRing _ a.val).1 a.property g).symm⟩
  naturality {A B} f := by
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    rfl

/-- **Trivial representations are left adjoint to global Ring invariants.**
For every $R$-module $V$ and $G$-representation $A$,
$\operatorname{Hom}_G(V_{\mathrm{triv}},A)\cong\operatorname{Hom}_R(V,A^G)$,
with the original-vector unit and invariant inclusion counit.

Source: derived here. -/
def globalInvariantsRingAdjunction :
    (trivialFunctor R G : ModuleCat.{w} R ⥤ Rep.{w} R G) ⊣ invariantsRingFunctor R G where
  unit := globalInvariantsRingUnit
  counit := globalInvariantsRingCounit
  left_triangle_components V := by
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    rfl
  right_triangle_components A := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl

/-- **Global Ring invariants are an actual right adjoint.** The functor
$A\mapsto A^G$ is right adjoint to the existing trivial-representation functor.

Source: derived here. -/
instance globalInvariantsRing_isRightAdjoint :
    (invariantsRingFunctor R G : Rep.{w} R G ⥤ ModuleCat.{w} R).IsRightAdjoint :=
  globalInvariantsRingAdjunction.isRightAdjoint

/-- **The existing trivial-representation functor is additive.** The actual
global adjunction and additive invariant functor give
$(f+g)_{\mathrm{triv}}=f_{\mathrm{triv}}+g_{\mathrm{triv}}$ for coefficient maps.

Source: derived here. -/
instance trivialRingFunctor_additive :
    (trivialFunctor R G : ModuleCat.{w} R ⥤ Rep.{w} R G).Additive :=
  globalInvariantsRingAdjunction.left_adjoint_additive

/-- **The global adjunct has the original coefficient value.** For
$f:V_{\mathrm{triv}}\to A$, the vector underlying its adjunct at $v$ is $f(v)$.

Source: derived here. -/
@[simp] lemma globalInvariantsRing_homEquiv_val (V : ModuleCat.{w} R)
    (A : Rep.{w} R G) (f : (trivialFunctor R G).obj V ⟶ A) (v : V) :
    ((globalInvariantsRingAdjunction.homEquiv V A f).hom v).val = f.hom v := rfl

/-- **The inverse global adjunct is the original fixed-point inclusion.** For
$f:V\to A^G$, its inverse adjunct sends $v$ to the original coefficient of $f(v)$.

Source: derived here. -/
@[simp] lemma globalInvariantsRing_homEquiv_symm_val (V : ModuleCat.{w} R)
    (A : Rep.{w} R G) (f : V ⟶ (invariantsRingFunctor R G).obj A) (v : V) :
    ((globalInvariantsRingAdjunction.homEquiv V A).symm f).hom v = (f.hom v).val := rfl

end

end Rep
