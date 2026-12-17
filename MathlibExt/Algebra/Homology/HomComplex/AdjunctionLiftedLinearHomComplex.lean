/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Homology.HomComplex.AdjunctionHomCochains
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
**The native integer-linear Hom complexes are isomorphic at a common height.**

Let $F\dashv G$ be additive between preadditive categories with Hom
universes $v_C,v_D$. The two native integer-linear Hom complexes for
$F(K)\to L$ and $K\to G(L)$ have coefficient groups in those respective
universes. Apply the existing module universe-lift functors into the common
height $h=\max(v_C,v_D)$.

The coefficientwise Hom adjunction is an integer-linear equivalence and
commutes with the native signed differential. Native componentwise complex
isomorphism therefore gives an actual isomorphism of the two lifted complexes.
All category and Hom universes are retained; neither functor is assumed exact
or to preserve products in its original category.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive]
  (adj : F ⊣ G) (K : CochainComplex C ℤ) (L : CochainComplex D ℤ)

/-- **Constructed common-height isomorphism of the native Hom complexes.**

Let $h=\max(v_C,v_D)$. Lift the native complexes
$\operatorname{Hom}_{\mathbb Z}(F(K),L)$ and
$\operatorname{Hom}_{\mathbb Z}(K,G(L))$ into $\operatorname{Mod}_{\mathbb Z}^h$.
The degree-$n$ component sends an original lifted cochain to the lift of
its coefficientwise Hom adjunction. Native signed differential commutation
earns the actual complex isomorphism.

Source: derived here.
-/
def adjunctionLiftedLinearHomComplexIso :
    letI : G.Additive := adj.right_adjoint_additive
    ((ModuleCat.uliftFunctor.{max vC vD, vD} ℤ).mapHomologicalComplex (.up ℤ)).obj
        (linearHomComplex ℤ ((F.mapHomologicalComplex (.up ℤ)).obj K) L) ≅
      ((ModuleCat.uliftFunctor.{max vC vD, vC} ℤ).mapHomologicalComplex (.up ℤ)).obj
        (linearHomComplex ℤ K ((G.mapHomologicalComplex (.up ℤ)).obj L)) := by
  letI : G.Additive := adj.right_adjoint_additive
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n => ((ULift.moduleEquiv (R := ℤ)).trans
      ((adjunctionHomCochainAddEquiv adj K L n).toIntLinearEquiv.trans
        (ULift.moduleEquiv (R := ℤ)).symm)).toModuleIso) ?_
  intro i j hij
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  change δ i j (adjunctionHomCochainAddEquiv adj K L i x.down) =
    adjunctionHomCochainAddEquiv adj K L j (δ i j x.down)
  exact (adjunctionHomCochainAddEquiv_δ adj K L i j x.down).symm

/-- **Original cochain coordinate of the forward lifted complex isomorphism.**

For a lifted degree-$n$ cochain $z:F(K)\to L$, the down-coordinate of
the constructed complex component is the original coefficientwise adjunction of $z$.
No universe identification or smaller-Hom-height premise is used.

Source: derived here.
-/
theorem adjunctionLiftedLinearHomComplexIso_hom_f_down (n : ℤ)
    (z : ULift.{max vC vD, vD} (Cochain ((F.mapHomologicalComplex (.up ℤ)).obj K) L n)) :
    (((adjunctionLiftedLinearHomComplexIso adj K L).hom.f n).hom z).down =
      adjunctionHomCochainAddEquiv adj K L n z.down := rfl

/-- **Original cochain coordinate of the inverse lifted complex isomorphism.**

For a lifted degree-$n$ cochain $z:K\to G(L)$, the down-coordinate of
the inverse complex component is the original inverse coefficientwise Hom adjunction.
The right-adjoint additive structure is the one earned from the original adjunction.

Source: derived here.
-/
theorem adjunctionLiftedLinearHomComplexIso_inv_f_down (n : ℤ) :
    letI : G.Additive := adj.right_adjoint_additive
    ∀ z : ULift.{max vC vD, vC} (Cochain K ((G.mapHomologicalComplex (.up ℤ)).obj L) n),
      (((adjunctionLiftedLinearHomComplexIso adj K L).inv.f n).hom z).down =
        (adjunctionHomCochainAddEquiv adj K L n).symm z.down := by
  letI : G.Additive := adj.right_adjoint_additive
  intro z
  rfl

end CochainComplex.HomComplex
