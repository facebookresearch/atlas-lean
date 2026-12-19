/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Lifted rank-one coefficient maps and their concrete cokernel projections

The scalar universe and coefficient universe are independent. First lift a
coefficient module, then use native linear Coyoneda at the lifted free unit.
Native linear equivalences give evaluation at the actual lifted unit. Its
naturality transfers the native universe-lift preservation of the particular
cokernel diagram. The resulting chart retains the concrete range quotient.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits Opposite

namespace ModuleCat

variable (R : Type u) [CommRing R]

/-- The native universe lift followed by represented linear Hom at the free unit. -/
abbrev liftedRankOneHomFunctor : ModuleCat.{v} R ⥤ ModuleCat.{max u v} R :=
  ModuleCat.uliftFunctor.{u, v} R ⋙
    (linearCoyoneda R (ModuleCat.{max u v} R)).obj
      (op (ModuleCat.of R (ULift.{v} R)))

/-- Evaluation at the lifted unit, using native Hom and free-unit equivalences. -/
def liftedRankOneHomLinearEquiv (M : ModuleCat.{v} R) :
    (liftedRankOneHomFunctor R).obj M ≃ₗ[R] (ModuleCat.uliftFunctor.{u, v} R).obj M := by
  let e : ULift.{v} R ≃ₗ[R] R := ULift.moduleEquiv
  exact (ModuleCat.homLinearEquiv (R := R) (S := R)).trans
    ((e.congrLeft (ULift.{u} M) R).trans
      (LinearMap.ringLmapEquivSelf R R (ULift.{u} M)))

@[simp]
lemma liftedRankOneHomLinearEquiv_apply (M : ModuleCat.{v} R)
    (h : (liftedRankOneHomFunctor R).obj M) :
    liftedRankOneHomLinearEquiv R M h = h.hom (ULift.up (1 : R)) := rfl

@[simp]
lemma liftedRankOneHomLinearEquiv_symm_apply (M : ModuleCat.{v} R)
    (x : (ModuleCat.uliftFunctor.{u, v} R).obj M) (a : ULift.{v} R) :
    ((liftedRankOneHomLinearEquiv R M).symm x).hom a = a.down • x := rfl

/-- The actual coefficient map acts by native postcomposition. -/
@[simp]
lemma liftedRankOneHomFunctor_map_apply {M N : ModuleCat.{v} R} (f : M ⟶ N)
    (h : (liftedRankOneHomFunctor R).obj M) (a : ULift.{v} R) :
    (((liftedRankOneHomFunctor R).map f).hom h).hom a =
      ULift.up (f.hom ((h.hom a).down)) := rfl

/-- Evaluation is natural for every actual coefficient morphism. -/
def liftedRankOneEvaluationIso :
    liftedRankOneHomFunctor R ≅ ModuleCat.uliftFunctor.{u, v} R :=
  NatIso.ofComponents (fun M => (liftedRankOneHomLinearEquiv R M).toModuleIso) (by
    intro M N f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    change ULift.up (f.hom ((h.hom (ULift.up (1 : R))).down)) =
      ULift.up (f.hom ((h.hom (ULift.up (1 : R))).down))
    rfl)

/-- The free-unit Hom functor preserves the particular native cokernel diagram. -/
lemma liftedRankOneHom_preservesCokernel {M N : ModuleCat.{v} R} (f : M ⟶ N) :
    PreservesColimit (parallelPair f 0) (liftedRankOneHomFunctor R) :=
  preservesColimit_of_natIso (parallelPair f 0) (liftedRankOneEvaluationIso R).symm

/-- The cofork is the native concrete range quotient mapped by the actual functor. -/
abbrev liftedRankOneCokernelCofork {M N : ModuleCat.{v} R} (f : M ⟶ N) :
    CokernelCofork ((liftedRankOneHomFunctor R).map f) :=
  (ModuleCat.cokernelCocone f).map (liftedRankOneHomFunctor R)

/-- Its universal property follows from native preservation, with no output premise. -/
def liftedRankOneCokernelIsColimit {M N : ModuleCat.{v} R} (f : M ⟶ N) :
    IsColimit (liftedRankOneCokernelCofork R f) := by
  letI := liftedRankOneHom_preservesCokernel R f
  exact (ModuleCat.cokernelCocone f).mapIsColimit
    (ModuleCat.cokernelIsColimit f) (liftedRankOneHomFunctor R)

/-- The actual mapped quotient projection on a native Hom coefficient. -/
@[simp]
lemma liftedRankOneCokernelCofork_π_apply {M N : ModuleCat.{v} R} (f : M ⟶ N)
    (h : (liftedRankOneHomFunctor R).obj N) (a : ULift.{v} R) :
    (((liftedRankOneCokernelCofork R f).π).hom h).hom a =
      ULift.up (f.hom.range.mkQ ((h.hom a).down)) := rfl

/-- The canonical cokernel is compared with that specific concrete coefficient quotient. -/
def liftedRankOneCokernelChart {M N : ModuleCat.{v} R} (f : M ⟶ N) :
    cokernel ((liftedRankOneHomFunctor R).map f) ≅
      (liftedRankOneCokernelCofork R f).pt :=
  (cokernelIsCokernel ((liftedRankOneHomFunctor R).map f)).coconePointUniqueUpToIso
    (liftedRankOneCokernelIsColimit R f)

/-- The chart is fixed by the native projection square. -/
@[reassoc]
lemma liftedRankOneCokernelChart_π {M N : ModuleCat.{v} R} (f : M ⟶ N) :
    cokernel.π ((liftedRankOneHomFunctor R).map f) ≫
        (liftedRankOneCokernelChart R f).hom =
      (liftedRankOneCokernelCofork R f).π :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel ((liftedRankOneHomFunctor R).map f))
    (liftedRankOneCokernelIsColimit R f) WalkingParallelPair.one

/-- At the unit, the projection square reads the original concrete quotient class. -/
lemma liftedRankOneCokernelChart_π_unit {M N : ModuleCat.{v} R} (f : M ⟶ N)
    (h : (liftedRankOneHomFunctor R).obj N) :
    (((cokernel.π ((liftedRankOneHomFunctor R).map f) ≫
      (liftedRankOneCokernelChart R f).hom).hom h).hom (ULift.up (1 : R))).down =
        f.hom.range.mkQ ((h.hom (ULift.up (1 : R))).down) := by
  have hp := congrArg
    (fun k : (liftedRankOneHomFunctor R).obj N ⟶
      (liftedRankOneCokernelCofork R f).pt =>
        ((k.hom h).hom (ULift.up (1 : R))).down)
    (liftedRankOneCokernelChart_π R f)
  simpa only [liftedRankOneCokernelCofork_π_apply] using hp

end ModuleCat
