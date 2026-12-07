/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.NativeKernelFiber
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.Homotopy

/-!
# The native acyclic quotient certificate for a cochain kernel fiber

For an actual short exact cochain sequence K→X→Y, the native kernel inclusion
K→cone(X→Y)[-1] and actual arrow-induced quotient to cone(id Y)[-1] are short
exact. The proof evaluates the original short exact sequence and tests maps
against the actual native cone projections and inclusions.

The quotient is acyclic by the native cone-identity homotopy and homology shift.
The native long exact homology sequence therefore earns the kernel-to-fiber
quasi-isomorphism. No quasi-isomorphism of the desired comparison is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.NativeKernelFiber

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

def row (S : ShortComplex (CochainComplex C ℤ)) : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (inclusion S.g S.f S.zero) (quotient S.g) (inclusion_quotient S.g S.f S.zero)

/-- The actual kernel-to-fiber row is short exact degreewise, as earned from
the original evaluated cochain short exact sequence. -/
theorem row_shortExact (S : ShortComplex (CochainComplex C ℤ)) (hS : S.ShortExact) :
    (row S).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  let E := eval C (ComplexShape.up ℤ) i
  have hE : (S.map E).ShortExact := hS.map_of_exact E
  haveI : Mono (S.f.f i) := hE.mono_f
  haveI : Epi (S.g.f i) := hE.epi_g
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A x hx
    have hx₁ : (x ≫ first S.g i) ≫ S.g.f i = 0 := by
      have hh := congrArg (fun f => f ≫ first (𝟙 S.X₃) i) hx
      simpa only [row, Category.assoc, quotient_first, CategoryTheory.Limits.zero_comp] using hh
    have hx₂ : x ≫ second S.g i = 0 := by
      have hh := congrArg (fun f => f ≫ second (𝟙 S.X₃) i) hx
      simpa only [row, Category.assoc, quotient_second, CategoryTheory.Limits.zero_comp] using hh
    obtain ⟨A', p, hp, y, hy⟩ := hE.exact.exact_up_to_refinements (x ≫ first S.g i) hx₁
    refine ⟨A', p, hp, y, ?_⟩
    apply ext_to S.g i
    · simpa only [row, Category.assoc, inclusion_first] using hy
    · simp only [row, Category.assoc, inclusion_second, hx₂,
        CategoryTheory.Limits.comp_zero]
  · rw [mono_iff_cancel_zero]
    intro A x hx
    apply (cancel_mono (S.f.f i)).1
    have hh := congrArg (fun f => f ≫ first S.g i) hx
    simpa only [row, Category.assoc, inclusion_first, CategoryTheory.Limits.zero_comp] using hh
  · rw [epi_iff_cancel_zero]
    intro A y hy
    apply ext_from (𝟙 S.X₃) i
    · apply (cancel_epi (S.g.f i)).1
      have hh := congrArg (fun f => (mappingCone.inl S.g).v i (i - 1) (by omega) ≫ f) hy
      simpa only [row, Category.assoc, inl_quotient_assoc,
        CategoryTheory.Limits.comp_zero] using hh
    · have hh := congrArg (fun f => (mappingCone.inr S.g).f (i - 1) ≫ f) hy
      simpa only [row, Category.assoc, inr_quotient_assoc,
        CategoryTheory.Limits.comp_zero] using hh

/-- The native identity cone homotopy gives zero actual fiber homology. -/
theorem identity_homology_isZero (Y : CochainComplex C ℤ) (i : ℤ) :
    IsZero ((fiber (𝟙 Y)).homology i) := by
  have hz : IsZero ((mappingCone (𝟙 Y)).homology (i - 1)) := by
    rw [IsZero.iff_id_eq_zero]
    simpa only [homologyMap_id, homologyMap_zero] using
      (mappingCone.homotopyToZeroOfId Y).homologyMap_eq (i - 1)
  exact (Iso.isZero_iff
    (((homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso (-1) i (i - 1) (by omega)).app
      (mappingCone (𝟙 Y)))).mpr hz

/-- The actual native acyclic quotient row earns the kernel-to-fiber
quasi-isomorphism at every cohomological degree. -/
theorem inclusion_quasiIso (S : ShortComplex (CochainComplex C ℤ)) (hS : S.ShortExact) :
    QuasiIso (inclusion S.g S.f S.zero) := by
  have hR := row_shortExact S hS
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hδ : hR.δ (i - 1) i (by omega) = 0 :=
    (identity_homology_isZero S.X₃ (i - 1)).eq_of_src _ 0
  have hg : homologyMap (row S).g i = 0 := (identity_homology_isZero S.X₃ i).eq_of_tgt _ 0
  haveI : Mono (homologyMap (row S).f i) := (hR.homology_exact₁ (i - 1) i (by omega)).mono_g hδ
  haveI : Epi (homologyMap (row S).f i) := (hR.homology_exact₂ i).epi_f hg
  exact isIso_of_mono_of_epi _

end CochainComplex.NativeKernelFiber
