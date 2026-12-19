/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.TorOrders.Right
public import MathlibExt.Algebra.Homology.ChainComplex.TensorCoefficient.LongExact
public import MathlibExt.Algebra.Category.ModuleCat.TensorBifunctor.Exact
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.Exactness
import Mathlib.Tactic

/-!
# The coefficient-variable boundary and element orders in the second input
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory TensorProduct
namespace ModuleCat.TorOrders
local notation "T" => Tor (ModuleCat ℤ) 1
variable (A B : ModuleCat.{0} ℤ)

private abbrev coeff (M : ModuleCat.{0} ℤ) := (tensorBifunctorAt ℤ).obj M
private abbrev P := projectiveResolution B
private abbrev homIso (M : ModuleCat.{0} ℤ) (n : ℕ) := (P B).isoLeftDerivedObj (coeff M) n

private lemma term_flat (i : ℕ) : Module.Flat ℤ ((P B).complex.X i) := by
  have : Projective ((P B).complex.X i) := inferInstance
  infer_instance

private def leftBoundary : ((T).obj A).obj B ⟶ A.projectiveShortComplex.X₁ ⊗ B :=
  let S := A.projectiveShortComplex
  (homIso B A 1).hom ≫ ChainComplex.TensorCoefficient.connecting ℤ (P B).complex (term_flat B)
    S A.shortExact_projectiveShortComplex 0 ≫ (homIso B S.X₁ 0).inv ≫
    ((tensoringLeft _).obj S.X₁).leftDerivedZeroIsoSelf.hom.app B

private lemma left_injective : Function.Injective (leftBoundary A B) := by
  let S := A.projectiveShortComplex
  let h := A.shortExact_projectiveShortComplex
  let H := ChainComplex.TensorCoefficient.homologyFunctor ℤ (P B).complex 1
  let c := ChainComplex.TensorCoefficient.connecting ℤ (P B).complex (term_flat B) S h 0
  have hz : IsZero (H.obj S.X₂) := by
    have _ := ModuleCat.tensorBifunctorAt_obj_preservesHomology.{0, 0, 0} ℤ S.X₂
    exact (Functor.isZero_leftDerived_obj_succ_of_preservesHomology (coeff S.X₂) B 0).of_iso
      (homIso B S.X₂ 1).symm
  have he := ChainComplex.TensorCoefficient.exact₃ ℤ (P B).complex (term_flat B) S h 0
  have : Mono c := he.mono_g (hz.eq_of_src _ _)
  let u := (((tensoringLeft _).obj S.X₁).leftDerivedZeroIsoSelf).app B
  exact u.toLinearEquiv.injective.comp ((homIso B S.X₁ 0).symm.toLinearEquiv.injective.comp
    (((ModuleCat.mono_iff_injective c).mp ‹Mono c›).comp (homIso B A 1).toLinearEquiv.injective))

/-- **Every element order in integral Tor occurs in the second input.**
For any abelian groups $A,B$ and $x\in\operatorname{Tor}_1^{\mathbb Z}(A,B)$, some element of
$B$ has the same order as $x$. In the coefficient exact sequence for a free presentation of
$A$, the middle free term has vanishing positive tensor homology. The boundary thus embeds
first Tor into the tensor of the relation group with $B$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.A, Exercise 6, printed p. 267, for the joint order criterion. The coefficient-boundary
realization is derived here. -/
lemma second_order (x : ((T).obj A).obj B) : ∃ b : B, addOrderOf b = addOrderOf x := by
  let _ := kernel_free A
  let d := leftBoundary A B
  obtain ⟨b, hb⟩ := order_free_tensor (R := ℤ) (A := B) (F := A.projectiveShortComplex.X₁) (d x)
  exact ⟨b, hb.trans (addOrderOf_injective d.hom.toAddMonoidHom (left_injective A B) x)⟩

end ModuleCat.TorOrders
