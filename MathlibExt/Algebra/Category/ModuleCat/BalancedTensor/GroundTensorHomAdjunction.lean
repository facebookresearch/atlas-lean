/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.LinearDualComplex
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# The ground-valued balanced tensor–Hom adjunction

For a right module `N` over a possibly noncommutative ground algebra `A`,
the actual functor `N ⊗_A -` is left adjoint to `Hom_k(N,-)`. The latter
has the native left algebra action by precomposition with the right action
on `N`. Its target argument needs only a ground module, with no algebra
action. The existing ground-linear currying coordinates give the adjunction.

Consequently balanced tensor preserves finite colimits over the arbitrary
commutative ground ring. It therefore has the native degree-zero derived
comparison, without flatness of `N`. Short exact sequences remain exact
at the last two terms after tensoring; their first map need not stay mono.
-/

@[expose] public section
noncomputable section

universe uk uA v

open CategoryTheory CategoryTheory.Limits MulOpposite
open scoped ModuleCat.Algebra

namespace ModuleCat.BalancedTensor

variable (k : Type uk) [CommRing k] (A : Type uA) [Ring A] [Algebra k A]
  (N : ModuleCat.{max uk uA v} Aᵐᵒᵖ)

/-- The actual Hom coefficient functor in its covariant ground target.
The stored algebra action remains native domain precomposition. -/
def groundHomTargetFunctor :
    ModuleCat.{max uk uA v} k ⥤ ModuleCat.{max uk uA v} A where
  obj I := rightCoefficientHom k A N I
  map h := rightCoefficientHomPostcomp k A N h
  map_id I := by
    apply ModuleCat.hom_ext
    ext f n
    rfl
  map_comp h h' := by
    apply ModuleCat.hom_ext
    ext f n
    rfl

@[simp] theorem groundHomTargetFunctor_map_apply
    {I I' : ModuleCat.{max uk uA v} k} (h : I ⟶ I')
    (f : rightCoefficientHom k A N I) (n : N) :
    ((groundHomTargetFunctor k A N).map h).hom f n = h.hom (f n) := rfl

instance groundHomTargetFunctor_additive : (groundHomTargetFunctor k A N).Additive where
  map_add h h' := by
    apply ModuleCat.hom_ext
    ext f n
    rfl

/-- Actual ground-linear currying defines a categorical adjunction, with
neither a commutative-algebra nor a coefficient-flatness hypothesis. -/
def groundTensorHomAdjunction :
    (functor k A N : ModuleCat.{max uk uA v} A ⥤ ModuleCat.{max uk uA v} k) ⊣
      groundHomTargetFunctor k A N :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X I => (groundBalancedDualEquiv k A N I X).toEquiv.symm
      homEquiv_naturality_left_symm := by
        intro X' X I f g
        exact groundBalancedDualEquiv_naturality_left k A N I f g
      homEquiv_naturality_right := by
        intro X I I' f h
        apply ModuleCat.hom_ext
        ext x n
        change h.hom (f.hom (TensorProduct.Balanced.mk k A N X n x)) =
          h.hom (f.hom (TensorProduct.Balanced.mk k A N X n x))
        rfl }

/-- The unit is the original balanced pure representative, curried in
the left module. -/
@[simp] theorem groundTensorHomAdjunction_unit_apply
    (X : ModuleCat.{max uk uA v} A) (x : X) (n : N) :
    ((groundTensorHomAdjunction k A N).unit.app X).hom x n =
      TensorProduct.Balanced.mk k A N X n x := rfl

/-- The counit is actual evaluation on a balanced representative. -/
@[simp] theorem groundTensorHomAdjunction_counit_mk
    (I : ModuleCat.{max uk uA v} k) (n : N) (f : rightCoefficientHom k A N I) :
    ((groundTensorHomAdjunction k A N).counit.app I).hom
      (TensorProduct.Balanced.mk k A N (rightCoefficientHom k A N I) n f) = f n :=
  groundBalancedDualEquiv_mk k A N I (rightCoefficientHom k A N I) (𝟙 _) n f

instance groundTensorFunctor_isLeftAdjoint :
    (functor k A N : ModuleCat.{max uk uA v} A ⥤ ModuleCat.{max uk uA v} k).IsLeftAdjoint :=
  (groundTensorHomAdjunction k A N).isLeftAdjoint

instance groundHomTargetFunctor_isRightAdjoint :
    (groundHomTargetFunctor k A N).IsRightAdjoint :=
  (groundTensorHomAdjunction k A N).isRightAdjoint

/-- Arbitrary-ground balanced tensor preserves finite colimits, so native
right-exact and degree-zero derived APIs are available for arbitrary `N`. -/
instance groundTensorFunctor_preservesFiniteColimits :
    PreservesFiniteColimits
      (functor k A N : ModuleCat.{max uk uA v} A ⥤ ModuleCat.{max uk uA v} k) :=
  inferInstance

/-- The actual Hom target functor is left exact for every right module.
No injectivity of the target or projectivity of the right module is used. -/
instance groundHomTargetFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (groundHomTargetFunctor k A N) := inferInstance

local instance groundTensor_additive :
    (functor k A N : ModuleCat.{max uk uA v} A ⥤ ModuleCat.{max uk uA v} k).Additive :=
  additive k A N

/-- Tensoring an actual short exact sequence gives a cokernel sequence.
This asserts exactness at the middle and an epic last map, not preservation
of the first monomorphism. -/
theorem groundTensor_map_shortExact_right
    (S : ShortComplex (ModuleCat.{max uk uA v} A)) (hS : S.ShortExact) :
    (S.map (functor k A N)).Exact ∧ Epi (S.map (functor k A N)).g := by
  letI := hS.epi_g
  let F := (functor k A N : ModuleCat.{max uk uA v} A ⥤ ModuleCat.{max uk uA v} k)
  have hc := CokernelCofork.mapIsColimit _ hS.exact.gIsCokernel F
  exact ⟨ShortComplex.exact_of_g_is_cokernel _ hc, inferInstance⟩

end ModuleCat.BalancedTensor
