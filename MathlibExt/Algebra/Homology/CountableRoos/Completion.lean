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

public import MathlibExt.Algebra.Homology.CountableRoos.Linear
public import MathlibExt.Algebra.Homology.ResolutionProductTailWeakObstructionExact
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Native countable Roos kernels, completion maps and adjacent obstructions

The compatible-sequence kernel is the actual limit of the given constant
inverse tower. The finite quotient projections of the tail cokernel form
a cone over the original power-range quotients. Its native limit lift is
the completion map. The kernel/image sequence of that actual map is short
exact without assuming surjectivity onto the completion.

The original first-coordinate boundary and drop maps give an exact
connecting sequence. Applying the native inverse-cycle obstruction API
retains its actual adjacent kernel. No graded spectral-sequence comparison
or vanishing of that kernel is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open LinearMap.CountableRoos

universe u v

namespace ModuleCat.CountableRoos

variable {k : Type u} [CommRing k]
  {V : Type v} [AddCommGroup V] [Module k V]

def tower (ρ : V →ₗ[k] V) : ℕᵒᵖ ⥤ ModuleCat k :=
  Functor.ofOpSequence (X := fun _ : ℕ => ModuleCat.of k V)
    (fun _ => ModuleCat.ofHom ρ)

def cyclesCone (ρ : V →ₗ[k] V) : Cone (tower ρ) where
  pt := ModuleCat.of k (difference ρ).ker
  π := NatTrans.ofOpSequence
    (fun n => ModuleCat.ofHom ((LinearMap.proj n).comp (difference ρ).ker.subtype))
    (fun n => by
      ext a
      change a.val n = ρ (a.val (n + 1))
      exact sub_eq_zero.mp (congrFun a.property n))

def cyclesConeIsLimit (ρ : V →ₗ[k] V) : IsLimit (cyclesCone ρ) := by
  let lift (s : Cone (tower ρ)) : s.pt ⟶ (cyclesCone ρ).pt := ModuleCat.ofHom
    ((LinearMap.pi (fun n => (s.π.app (Opposite.op n)).hom)).codRestrict
      (difference ρ).ker (fun x => by
        apply LinearMap.mem_ker.mpr
        funext n
        change (s.π.app (Opposite.op n)) x -
          ρ ((s.π.app (Opposite.op (n + 1))) x) = 0
        have h := congrArg (fun f => f x) (s.w (homOfLE (Nat.le_succ n)).op)
        simp only [tower, Functor.ofOpSequence_map_homOfLE_succ,
          ModuleCat.comp_apply, ModuleCat.ofHom_apply] at h
        exact sub_eq_zero.mpr h.symm))
  refine { lift := lift, fac := ?_, uniq := ?_ }
  · intro s j
    cases j with
    | op n => ext x; rfl
  · intro s m hm
    ext x
    apply Subtype.ext
    funext n
    exact congrArg (fun f => f x) (hm (Opposite.op n))

/-- The usual compatible-sequence model is a native limit, rather than
an extra premise identifying a chosen object with the limit. -/
def limitCyclesIso (ρ : V →ₗ[k] V) :
    limit (tower ρ) ≅ ModuleCat.of k (difference ρ).ker :=
  limit.isoLimitCone ⟨cyclesCone ρ, cyclesConeIsLimit ρ⟩

def differenceCokernelIso (ρ : V →ₗ[k] V) :
    cokernel (ModuleCat.ofHom (difference ρ)) ≅ ModuleCat.of k (Cokernel ρ) :=
  ModuleCat.cokernelIsoRangeQuotient _

def tailDifferenceCokernelIso (ρ : V →ₗ[k] V) :
    cokernel (ModuleCat.ofHom (tailDifference ρ)) ≅ ModuleCat.of k (TailCokernel ρ) :=
  ModuleCat.cokernelIsoRangeQuotient _

@[reassoc]
theorem differenceCokernelIso_projection (ρ : V →ₗ[k] V) :
    cokernel.π (ModuleCat.ofHom (difference ρ)) ≫ (differenceCokernelIso ρ).hom =
      ModuleCat.ofHom (difference ρ).range.mkQ :=
  ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom _

@[reassoc]
theorem tailDifferenceCokernelIso_projection (ρ : V →ₗ[k] V) :
    cokernel.π (ModuleCat.ofHom (tailDifference ρ)) ≫
        (tailDifferenceCokernelIso ρ).hom =
      ModuleCat.ofHom (tailDifference ρ).range.mkQ :=
  ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom _

def finiteTower (ρ : V →ₗ[k] V) : ℕᵒᵖ ⥤ ModuleCat k :=
  Functor.ofOpSequence (X := fun n => ModuleCat.of k (FiniteQuotient ρ n))
    (fun n => ModuleCat.ofHom (finiteTransition ρ n (n + 1) (Nat.le_succ n)))

def completionCone (ρ : V →ₗ[k] V) : Cone (finiteTower ρ) where
  pt := ModuleCat.of k (TailCokernel ρ)
  π := NatTrans.ofOpSequence (fun n => ModuleCat.ofHom (finiteProjection ρ n))
    (fun n => by
      ext q
      exact (congrArg (fun f => f q) (finiteProjection_step ρ n)).symm)

def completion (ρ : V →ₗ[k] V) :
    ModuleCat.of k (TailCokernel ρ) ⟶ limit (finiteTower ρ) :=
  limit.lift _ (completionCone ρ)

@[reassoc]
theorem completion_π (ρ : V →ₗ[k] V) (n : ℕ) :
    completion ρ ≫ limit.π (finiteTower ρ) (Opposite.op n) =
      ModuleCat.ofHom (finiteProjection ρ n) :=
  limit.lift_π _ _ _

theorem completion_projection_boundary (ρ : V →ₗ[k] V) (n : ℕ) (x : V) :
    limit.π (finiteTower ρ) (Opposite.op n) (completion ρ (boundary ρ x)) =
      (powerRange ρ (n + 1)).mkQ x := by
  have h := congrArg (fun f => f (boundary ρ x)) (completion_π ρ n)
  simpa only [ModuleCat.comp_apply, ModuleCat.ofHom_apply,
    finiteProjection_boundary] using h

/-- The actual kernel/image sequence of the native completion map. -/
def completionShortComplex (ρ : V →ₗ[k] V) : ShortComplex (ModuleCat k) :=
  ShortComplex.moduleCatMk (completion ρ).hom.ker.subtype
    (completion ρ).hom.rangeRestrict (by
      ext x
      apply Subtype.ext
      exact x.property)

theorem completionShortComplex_shortExact (ρ : V →ₗ[k] V) :
    (completionShortComplex ρ).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro q hq
    have h : completion ρ q = 0 := congrArg Subtype.val hq
    exact ⟨⟨q, h⟩, rfl⟩
  · exact (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro x
    obtain ⟨q, hq⟩ := x.property
    exact ⟨q, Subtype.ext hq⟩

def connecting (ρ : V →ₗ[k] V) :
    ModuleCat.of k V ⟶ (completionShortComplex ρ).X₂ :=
  ModuleCat.ofHom (boundary ρ)

def totalComparison (ρ : V →ₗ[k] V) :
    (completionShortComplex ρ).X₂ ⟶ ModuleCat.of k (Cokernel ρ) :=
  ModuleCat.ofHom (tailToCokernel ρ)

def adjacentCompletion (ρ : V →ₗ[k] V) :
    (completionShortComplex ρ).X₁ ⟶ ModuleCat.of k (Cokernel ρ) :=
  (completionShortComplex ρ).f ≫ totalComparison ρ

theorem connecting_totalComparison (ρ : V →ₗ[k] V) :
    connecting ρ ≫ totalComparison ρ = 0 := by
  ext x
  exact tailToCokernel_boundary ρ x

theorem connecting_totalComparison_exact (ρ : V →ₗ[k] V) :
    (ShortComplex.mk (connecting ρ) (totalComparison ρ)
      (connecting_totalComparison ρ)).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro q hq
  exact (boundary_tailToCokernel_exact ρ q).mp hq

abbrev ActualCycles (ρ : V →ₗ[k] V) := kernel (connecting ρ)

abbrev InverseCycles (ρ : V →ₗ[k] V) :=
  kernel (connecting ρ ≫ (completionShortComplex ρ).g)

abbrev AdjacentKernel (ρ : V →ₗ[k] V) := kernel (adjacentCompletion ρ)

/-- This is the native obstruction sequence of the actual boundary,
completion and total-drop maps. -/
def obstructionShortComplex (ρ : V →ₗ[k] V) : ShortComplex (ModuleCat k) :=
  ShortComplex.InverseCycle.shortComplex
    (completionShortComplex ρ) (completionShortComplex_shortExact ρ)
    (connecting ρ) (totalComparison ρ) (𝟙 _)
    (adjacentCompletion ρ) (by simp [adjacentCompletion])
    (connecting_totalComparison ρ)

theorem obstructionShortComplex_shortExact (ρ : V →ₗ[k] V) :
    (obstructionShortComplex ρ).ShortExact :=
  ShortComplex.InverseCycle.shortExact
    (completionShortComplex ρ) (completionShortComplex_shortExact ρ)
    (connecting ρ) (totalComparison ρ) (𝟙 _)
    (adjacentCompletion ρ) (by simp [adjacentCompletion])
    (connecting_totalComparison ρ) (connecting_totalComparison_exact ρ)

def inverseCycleCokernelIso (ρ : V →ₗ[k] V) :
    cokernel (obstructionShortComplex ρ).f ≅ AdjacentKernel ρ :=
  ShortComplex.InverseCycle.cokernelIso
    (completionShortComplex ρ) (completionShortComplex_shortExact ρ)
    (connecting ρ) (totalComparison ρ) (𝟙 _)
    (adjacentCompletion ρ) (by simp [adjacentCompletion])
    (connecting_totalComparison ρ) (connecting_totalComparison_exact ρ)

@[reassoc]
theorem inverseCycleCokernelIso_projection (ρ : V →ₗ[k] V) :
    cokernel.π (obstructionShortComplex ρ).f ≫ (inverseCycleCokernelIso ρ).hom =
      (obstructionShortComplex ρ).g :=
  ShortComplex.InverseCycle.cokernelIso_π
    (completionShortComplex ρ) (completionShortComplex_shortExact ρ)
    (connecting ρ) (totalComparison ρ) (𝟙 _)
    (adjacentCompletion ρ) (by simp [adjacentCompletion])
    (connecting_totalComparison ρ) (connecting_totalComparison_exact ρ)

/-- The obstruction retains the original full boundary map after both
kernel inclusions; this is the equation used by concrete nonzero clients. -/
@[reassoc]
theorem obstruction_projection (ρ : V →ₗ[k] V) :
    (obstructionShortComplex ρ).g ≫ kernel.ι (adjacentCompletion ρ) ≫
        (completionShortComplex ρ).f =
      kernel.ι (connecting ρ ≫ (completionShortComplex ρ).g) ≫ connecting ρ := by
  unfold obstructionShortComplex
  rw [ShortComplex.InverseCycle.adjacent_ι_assoc, ShortComplex.InverseCycle.raw_f]

/-- The corestriction to the actual image retains the native completion map. -/
@[reassoc]
theorem completionShortComplex_image_inclusion (ρ : V →ₗ[k] V) :
    (completionShortComplex ρ).g ≫ ModuleCat.ofHom (completion ρ).hom.range.subtype =
      completion ρ := by
  ext q
  rfl

end ModuleCat.CountableRoos
