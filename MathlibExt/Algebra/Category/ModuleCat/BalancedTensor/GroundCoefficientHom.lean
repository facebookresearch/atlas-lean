/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.GroundBifunctor
public import Mathlib.Algebra.Module.Hom
public import Mathlib.Algebra.Module.LinearMap.Basic

/-!
# Ground-linear Hom coefficients of a right module

Let `k` be commutative and `A` a possibly noncommutative `k`-algebra.
For a right `A`-module `N` and a `k`-module `I`, ground-linear maps
`N → I` form a left `A`-module by `(a • f)(n) = f(n • a)`.
The action is the existing native domain action, restricted through the
double opposite. No action of `A` on `I` is supplied or required.

The actual ground restriction is canonically the pointwise ground module
on linear maps. Right coefficient maps act contravariantly by
precomposition, and ground target maps act covariantly by postcomposition.
All scalar and module-carrier universes remain independent.
-/

@[expose] public section
noncomputable section

universe uk uA w z

open CategoryTheory MulOpposite Opposite
open scoped ModuleCat.Algebra

namespace ModuleCat.BalancedTensor

variable (k : Type uk) [CommRing k] (A : Type uA) [Ring A] [Algebra k A]

private def domainOppositeRingHom : A →+* Aᵐᵒᵖᵈᵐᵃ where
  toFun a := DomMulAct.mk (op a)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The native domain-action module, pulled back through the actual
double opposite, acts on ground-linear maps out of a right module. -/
@[instance_reducible]
def rightCoefficientHomModule (N : ModuleCat.{w} Aᵐᵒᵖ) (I : ModuleCat.{z} k) :
    Module A (N →ₗ[k] I) := by
  exact Module.compHom (N →ₗ[k] I) (domainOppositeRingHom A)

/-- The left algebra coefficient module of ground-linear maps. -/
@[implicit_reducible]
def rightCoefficientHom (N : ModuleCat.{w} Aᵐᵒᵖ) (I : ModuleCat.{z} k) :
    ModuleCat.{max w z} A := by
  letI := rightCoefficientHomModule k A N I
  exact ModuleCat.of A (N →ₗ[k] I)

/-- The actual algebra action is precomposition with the right action. -/
@[simp]
theorem rightCoefficientHom_smul_apply (N : ModuleCat.{w} Aᵐᵒᵖ) (I : ModuleCat.{z} k)
    (a : A) (f : rightCoefficientHom k A N I) (n : N) :
    (a • f) n = f (op a • n) := by
  change ((DomMulAct.mk (op a)) • (show N →ₗ[k] I from f)) n = f (op a • n)
  exact DomMulAct.mk_smul_linearMap_apply (op a) f n

/-- Ground scalars in the stored algebra module act pointwise through
the given ground target module. -/
@[simp]
theorem rightCoefficientHom_ground_smul_apply
    (N : ModuleCat.{w} Aᵐᵒᵖ) (I : ModuleCat.{z} k)
    (r : k) (f : rightCoefficientHom k A N I) (n : N) :
    (r • f) n = r • f n := by
  change ((algebraMap k A r) • f) n = r • f n
  rw [rightCoefficientHom_smul_apply]
  exact (show N →ₗ[k] I from f).map_smul r n

/-- The actual ground restriction of the stored coefficient module is
the native pointwise ground module on linear maps. -/
def rightCoefficientHomGroundIso (N : ModuleCat.{w} Aᵐᵒᵖ) (I : ModuleCat.{z} k) :
    (ModuleCat.restrictScalars (algebraMap k A)).obj (rightCoefficientHom k A N I) ≅
      ModuleCat.of k (N →ₗ[k] I) :=
  (LinearEquiv.ofLinear
    { toFun := fun f => f
      map_add' _ _ := rfl
      map_smul' r f := by
        apply LinearMap.ext
        intro n
        exact rightCoefficientHom_ground_smul_apply k A N I r f n }
    { toFun := fun f => f
      map_add' _ _ := rfl
      map_smul' r f := by
        apply LinearMap.ext
        intro n
        exact (rightCoefficientHom_ground_smul_apply k A N I r f n).symm }
    (by ext f; rfl) (by ext f; rfl)).toModuleIso

/-- Right coefficient maps give actual algebra-linear precomposition. -/
def rightCoefficientHomPrecomp {N N' : ModuleCat.{w} Aᵐᵒᵖ}
    (g : N ⟶ N') (I : ModuleCat.{z} k) :
    rightCoefficientHom k A N' I ⟶ rightCoefficientHom k A N I := by
  let g₀ := ((ModuleCat.restrictScalars (algebraMap k Aᵐᵒᵖ)).map g).hom
  exact ModuleCat.ofHom
    { toFun := fun f => f.comp g₀
      map_add' _ _ := by ext n; rfl
      map_smul' a f := by
        apply LinearMap.ext
        intro n
        change (a • f) (g.hom n) = (a • f.comp g₀) n
        rw [rightCoefficientHom_smul_apply, rightCoefficientHom_smul_apply]
        change f (op a • g.hom n) = f (g.hom (op a • n))
        rw [g.hom.map_smul] }

@[simp]
theorem rightCoefficientHomPrecomp_apply {N N' : ModuleCat.{w} Aᵐᵒᵖ}
    (g : N ⟶ N') (I : ModuleCat.{z} k) (f : rightCoefficientHom k A N' I) (n : N) :
    (rightCoefficientHomPrecomp k A g I).hom f n = f (g.hom n) := rfl

/-- Ground target maps give algebra-linear postcomposition; the target
needs only its given ground module structure. -/
def rightCoefficientHomPostcomp (N : ModuleCat.{w} Aᵐᵒᵖ)
    {I I' : ModuleCat.{z} k} (h : I ⟶ I') :
    rightCoefficientHom k A N I ⟶ rightCoefficientHom k A N I' :=
  ModuleCat.ofHom
    { toFun := fun f => h.hom.comp f
      map_add' f g := by
        ext n
        exact h.hom.map_add (f n) (g n)
      map_smul' a f := by
        ext n
        change h.hom ((a • f) n) = (a • h.hom.comp f) n
        rw [rightCoefficientHom_smul_apply, rightCoefficientHom_smul_apply]
        rfl }

@[simp]
theorem rightCoefficientHomPostcomp_apply (N : ModuleCat.{w} Aᵐᵒᵖ)
    {I I' : ModuleCat.{z} k} (h : I ⟶ I') (f : rightCoefficientHom k A N I) (n : N) :
    (rightCoefficientHomPostcomp k A N h).hom f n = h.hom (f n) := rfl

/-- Coefficient precomposition reverses composition. -/
@[simp]
theorem rightCoefficientHomPrecomp_comp
    {N N' N'' : ModuleCat.{w} Aᵐᵒᵖ} (g : N ⟶ N') (h : N' ⟶ N'') (I : ModuleCat.{z} k) :
    rightCoefficientHomPrecomp k A (g ≫ h) I =
      rightCoefficientHomPrecomp k A h I ≫ rightCoefficientHomPrecomp k A g I := by
  apply ModuleCat.hom_ext
  ext f n
  rfl

@[simp]
theorem rightCoefficientHomPrecomp_id (N : ModuleCat.{w} Aᵐᵒᵖ) (I : ModuleCat.{z} k) :
    rightCoefficientHomPrecomp k A (𝟙 N) I = 𝟙 (rightCoefficientHom k A N I) := by
  apply ModuleCat.hom_ext
  ext f n
  rfl

/-- The actual coefficient Hom functor is contravariant in the right
algebra module, with the native precomposition action. -/
def rightCoefficientHomFunctor (I : ModuleCat.{z} k) :
    (ModuleCat.{w} Aᵐᵒᵖ)ᵒᵖ ⥤ ModuleCat.{max w z} A where
  obj N := rightCoefficientHom k A (unop N) I
  map g := rightCoefficientHomPrecomp k A g.unop I
  map_id N := rightCoefficientHomPrecomp_id k A (unop N) I
  map_comp g h := by
    change rightCoefficientHomPrecomp k A (h.unop ≫ g.unop) I =
      rightCoefficientHomPrecomp k A g.unop I ≫ rightCoefficientHomPrecomp k A h.unop I
    exact rightCoefficientHomPrecomp_comp k A h.unop g.unop I

instance rightCoefficientHomFunctor_additive (I : ModuleCat.{z} k) :
    (rightCoefficientHomFunctor k A I).Additive where
  map_add g h := by
    apply ModuleCat.hom_ext
    ext f n
    change f (g.unop.hom n + h.unop.hom n) = f (g.unop.hom n) + f (h.unop.hom n)
    exact f.map_add _ _

/-- Ground scalar multiplication of right coefficient maps remains
pointwise scalar multiplication after contravariant Hom. -/
instance rightCoefficientHomFunctor_linear (I : ModuleCat.{z} k) :
    (rightCoefficientHomFunctor k A I).Linear k where
  map_smul g r := by
    apply ModuleCat.hom_ext
    ext f n
    change f (r • g.unop.hom n) = (r •
      ((rightCoefficientHomPrecomp k A g.unop I).hom f)) n
    rw [rightCoefficientHom_ground_smul_apply]
    exact f.map_smul r _

/-- The two coefficient variables commute through actual composition. -/
theorem rightCoefficientHomPrecomp_postcomp {N N' : ModuleCat.{w} Aᵐᵒᵖ}
    (g : N ⟶ N') {I I' : ModuleCat.{z} k} (h : I ⟶ I') :
    rightCoefficientHomPostcomp k A N' h ≫ rightCoefficientHomPrecomp k A g I' =
      rightCoefficientHomPrecomp k A g I ≫ rightCoefficientHomPostcomp k A N h := by
  apply ModuleCat.hom_ext
  ext f n
  rfl

end ModuleCat.BalancedTensor
