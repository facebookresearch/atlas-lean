/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monad.CartesianFactorization
public import MathlibExtTest.CategoryTheory.NatTrans.CartesianMorphismsTest
public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Lattice

/-!
# Tests for factorizations from the unit of an idempotent monad

The Galois insertion `r = ![0, 1, 1, 2] ⊣ i = ![0, 2, 3]` between `Fin 4` and `Fin 3` gives the
idempotent monad `T` on `Fin 4` with `T = ![0, 2, 2, 3]`. The chain has pullbacks (meets) and `T`
preserves them as a composite of right adjoints. The factorization of `1 ≤ 3` passes through
`2`: its first map `1 ≤ 2` is inverted by `T` and its second map `2 ≤ 3` has a pullback unit
square. The morphism `1 ≤ 2` does not lift against itself, so the right class is not all of the
morphisms.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty

namespace MathlibExtTest.CartesianFactorization

open MathlibExtTest.CartesianMorphisms

section Abstract

universe v u

variable {C : Type u} [Category.{v} C] {X Y : C}

-- For an idempotent monad, the unit is invertible at `T.obj X` and `T` inverts the unit.
example (M : Monad C) [IsIso M.μ] (X : C) :
    IsIso (M.η.app (M.obj X)) ∧ IsIso (M.map (M.η.app X)) :=
  ⟨Monad.isIso_η_app_obj M X, Monad.isIso_map_η_app M X⟩

example (M : Monad C) [IsIso M.μ] [HasPullbacks C]
    [PreservesLimitsOfShape WalkingCospan M.toFunctor] :
    HasFactorization ((isomorphisms C).inverseImage M.toFunctor) M.η.cartesianMorphisms ∧
      IsWeakFactorizationSystem ((isomorphisms C).inverseImage M.toFunctor)
        M.η.cartesianMorphisms :=
  ⟨Monad.hasFactorization_cartesianMorphisms M,
    Monad.isWeakFactorizationSystem_cartesianMorphisms M⟩

-- The factorization of `f` through the chosen pullback, for an idempotent monad preserving it.
example (M : Monad C) [IsIso M.μ] (f : X ⟶ Y) [HasPullback (M.η.app Y) (M.map f)]
    [PreservesLimit (cospan (M.η.app Y) (M.map f)) M.toFunctor] :
    (Monad.cartesianMapFactorizationData M f).i ≫ (Monad.cartesianMapFactorizationData M f).p =
      f ∧ (Monad.cartesianMapFactorizationData M f).p = pullback.fst _ _ :=
  ⟨(Monad.cartesianMapFactorizationData M f).fac, rfl⟩

end Abstract

section Chain

def restrictFn : Fin 4 → Fin 3 := ![0, 1, 1, 2]
def inclusionFn : Fin 3 → Fin 4 := ![0, 2, 3]
def leftFn : Fin 3 → Fin 4 := ![0, 1, 3]

theorem left_restrict : GaloisConnection leftFn restrictFn := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

theorem restrict_inclusion : GaloisConnection restrictFn inclusionFn := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

/-- The monad `inclusionFn ∘ restrictFn = ![0, 2, 2, 3]` on `Fin 4`. -/
abbrev T : Monad (Fin 4) := restrict_inclusion.adjunction.toMonad

theorem T_obj (x : Fin 4) : T.obj x = closureFn x := by
  fin_cases x <;> rfl

instance : IsIso T.μ := by
  have : ∀ x : Fin 4, IsIso (T.μ.app x) := fun x ↦
    isIso_of_le _ (by fin_cases x <;> decide)
  exact NatIso.isIso_of_isIso_app _

instance : PreservesLimitsOfShape WalkingCospan T.toFunctor := by
  have : restrict_inclusion.monotone_l.functor.IsRightAdjoint :=
    left_restrict.adjunction.isRightAdjoint
  have : restrict_inclusion.monotone_u.functor.IsRightAdjoint :=
    restrict_inclusion.adjunction.isRightAdjoint
  change PreservesLimitsOfShape WalkingCospan
    (restrict_inclusion.monotone_l.functor ⋙ restrict_inclusion.monotone_u.functor)
  infer_instance

example : HasPullbacks (Fin 4) := inferInstance

-- The morphisms inverted by `T` and the morphisms with a pullback unit square form a weak
-- factorization system on `Fin 4`.
example : IsWeakFactorizationSystem ((isomorphisms (Fin 4)).inverseImage T.toFunctor)
    T.η.cartesianMorphisms := inferInstance

def f₁₃ : (1 : Fin 4) ⟶ 3 := homOfLE (by decide)

-- The factorization of `1 ≤ 3` passes through `2`.
theorem factorization_obj : (Monad.cartesianMapFactorizationData T f₁₃).Z = 2 := by
  have hP := IsPullback.of_hasPullback (T.η.app 3) (T.map f₁₃)
  exact le_antisymm (leOfHom (pullback.snd (T.η.app 3) (T.map f₁₃)))
    (le_of_isPullback hP (by decide) (by decide))

example : IsIso (T.map (Monad.cartesianFactorizationLift T f₁₃)) :=
  Monad.isIso_map_cartesianFactorizationLift T f₁₃

example : T.η.cartesianMorphisms (pullback.fst (T.η.app 3) (T.map f₁₃)) :=
  Monad.pullback_fst_mem_cartesianMorphisms T f₁₃

example : IsIso (T.map (pullback.snd (T.η.app 3) (T.map f₁₃))) :=
  Monad.isIso_map_pullback_snd T f₁₃

-- `T` inverts `1 ≤ 2`, and `1 ≤ 2` has no pullback unit square; hence it does not lift against
-- itself, although it lifts against `2 ≤ 3`.
def f₁₂ : (1 : Fin 4) ⟶ 2 := homOfLE (by decide)
def f₂₃ : (2 : Fin 4) ⟶ 3 := homOfLE (by decide)

instance : IsIso (T.map f₁₂) := isIso_of_le _ (by decide)

theorem cartesian_f₂₃ : T.η.cartesianMorphisms f₂₃ :=
  isPullback_of_forall_le _ _ _ _ (by decide)

example : HasLiftingProperty f₁₂ f₂₃ :=
  NatTrans.hasLiftingProperty_of_cartesianMorphisms T.η cartesian_f₂₃

example : ¬ HasLiftingProperty f₁₂ f₁₂ := by
  intro h
  have sq : CommSq (𝟙 (1 : Fin 4)) f₁₂ f₁₂ (𝟙 2) := ⟨Subsingleton.elim _ _⟩
  exact absurd (leOfHom sq.lift) (by decide)

end Chain

end MathlibExtTest.CartesianFactorization
