/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.InitialPageTower

/-!
# Vanishing of genuine infinity terms after a finite page

If a page term vanishes, its initial-stage projection is zero. Hence the
cycle subobject of that stage is also its boundary subobject. Infinite
cycles lie below that finite stage, while infinite boundaries contain it.
The genuine infinity quotient is therefore zero. The proof uses the
original stage inclusions and kernels, without a stable-page comparison.
-/

@[expose] public noncomputable section

namespace CategoryTheory.SpectralSequence

open Limits

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- A zero finite page makes its cycle stage a boundary stage, through the
kernel of the original stage projection. -/
theorem initialPageCycleSubobject_le_boundary_of_isZero_page
    (S : SpectralSequence C c r₀) (i : κ) (k : ℕ)
    (h0 : IsZero ((S.page (r₀ + k) (by omega)).X i)) :
    initialPageCycleSubobject S i k ≤ initialPageBoundarySubobject S i k := by
  let s := initialPageStage S i k
  letI : Mono s.incl := s.mono_incl
  have hproj : s.proj = 0 := h0.eq_zero_of_tgt s.proj
  change Subobject.mk s.incl ≤ Subobject.mk (kernel.ι s.proj ≫ s.incl)
  refine Subobject.mk_le_mk_of_comm
    (kernel.lift s.proj (𝟙 s.obj) (by rw [hproj]; simp)) ?_
  rw [← Category.assoc, kernel.lift_ι, Category.id_comp]

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

/-- If any actual finite page term vanishes, the genuine initial-page
infinity term at that position is zero. -/
theorem isZero_initialPageInfinity_of_isZero_page
    (S : SpectralSequence C c r₀) (i : κ) (k : ℕ)
    (h0 : IsZero ((S.page (r₀ + k) (by omega)).X i)) :
    IsZero (initialPageInfinity S i) := by
  have hreverse : initialPageCyclesInfinity S i ≤ initialPageBoundariesInfinity S i :=
    (iInf_le (fun l => initialPageCycleSubobject S i l) k).trans
      ((initialPageCycleSubobject_le_boundary_of_isZero_page S i k h0).trans
        (le_iSup (fun l => initialPageBoundarySubobject S i l) k))
  have heq : initialPageBoundariesInfinity S i = initialPageCyclesInfinity S i :=
    le_antisymm (initialPageBoundariesInfinity_le_cycles S i) hreverse
  let e := Subobject.isoOfEq (initialPageBoundariesInfinity S i)
    (initialPageCyclesInfinity S i) heq
  letI : IsIso (Subobject.ofLE (initialPageBoundariesInfinity S i)
      (initialPageCyclesInfinity S i) (initialPageBoundariesInfinity_le_cycles S i)) :=
    inferInstanceAs (IsIso e.hom)
  exact isZero_cokernel_of_epi _

end CategoryTheory.SpectralSequence
