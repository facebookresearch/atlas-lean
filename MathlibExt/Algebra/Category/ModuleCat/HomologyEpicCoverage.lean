/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyEpicCoverage
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# Original cycle and boundary lifts for surjectivity on module homology

For a map of short complexes of modules over an arbitrary ring, every target
homology class is reached exactly when every actual target cycle is a source
cycle image plus an original target boundary. The witnesses are elements
of the native cycle object and the original first target module.

The criterion uses the canonical cycle map and boundary map; it introduces
no chosen homology model, flatness premise or supplied reader equality.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ShortComplex

variable {R : Type u} [Ring R]
  {S T : ShortComplex (ModuleCat.{v} R)}

/-- A module map is epic on homology precisely when each target cycle has
an original source-cycle lift modulo an original target boundary. -/
theorem epi_homologyMap_iff_cycle_boundary_lifts (φ : S ⟶ T) :
    Epi (homologyMap φ) ↔
      ∀ z : T.cycles, ∃ x : S.cycles, ∃ b : T.X₁,
        cyclesMap φ x + T.toCycles b = z := by
  rw [epi_homologyMap_iff_epi_cycleBoundaryCover, ModuleCat.epi_iff_surjective]
  constructor
  · intro h z
    obtain ⟨y, hy⟩ := h z
    refine ⟨biprod.fst y, biprod.snd y, ?_⟩
    change (homologyCycleBoundaryCover φ) y = z at hy
    rw [homologyCycleBoundaryCover, biprod.desc_eq] at hy
    change cyclesMap φ (biprod.fst y) + T.toCycles (biprod.snd y) = z at hy
    exact hy
  · intro h z
    obtain ⟨x, b, hxb⟩ := h z
    refine ⟨(biprod.inl : S.cycles ⟶ S.cycles ⊞ T.X₁) x +
      (biprod.inr : T.X₁ ⟶ S.cycles ⊞ T.X₁) b, ?_⟩
    have hx : homologyCycleBoundaryCover φ (biprod.inl x) = cyclesMap φ x :=
      congrArg (fun f : S.cycles ⟶ T.cycles => f x)
        (inl_homologyCycleBoundaryCover φ)
    have hb : homologyCycleBoundaryCover φ (biprod.inr b) = T.toCycles b :=
      congrArg (fun f : T.X₁ ⟶ T.cycles => f b)
        (inr_homologyCycleBoundaryCover φ)
    change (homologyCycleBoundaryCover φ).hom
      ((biprod.inl : S.cycles ⟶ S.cycles ⊞ T.X₁).hom x +
        (biprod.inr : T.X₁ ⟶ S.cycles ⊞ T.X₁).hom b) = z
    rw [map_add, hx, hb]
    exact hxb

end CategoryTheory.ShortComplex
