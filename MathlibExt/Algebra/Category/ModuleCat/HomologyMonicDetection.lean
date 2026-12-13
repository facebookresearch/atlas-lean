/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyMonicDetection
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# Original boundary detection for injectivity on module homology

For a map of short complexes of modules over any ring, injectivity on homology
means that every source cycle mapped to an original target boundary is itself
an original source boundary. The statement retains the native cycle objects,
the actual cycle map and the original first source and target modules.

The proof uses the native homology inclusion, opcycle quotient and projection;
it requires no chosen model of homology or additional module hypotheses.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ShortComplex

variable {R : Type u} [Ring R]
  {S T : ShortComplex (ModuleCat.{v} R)}

private theorem homologyπ_eq_zero_iff_boundary
    (S : ShortComplex (ModuleCat.{v} R)) (x : S.cycles) :
    S.homologyπ x = 0 ↔ ∃ a : S.X₁, S.toCycles a = x := by
  have hπ : S.homologyπ x = 0 ↔ S.pOpcycles (S.iCycles x) = 0 := by
    have h := congrArg (fun f : S.cycles ⟶ S.opcycles => f x) S.homology_π_ι
    change S.homologyι (S.homologyπ x) = S.pOpcycles (S.iCycles x) at h
    constructor
    · intro hx
      simpa only [hx, map_zero] using h.symm
    · intro hx
      apply (ModuleCat.mono_iff_injective S.homologyι).1 inferInstance
      simpa only [map_zero] using h.trans hx
  rw [hπ, S.moduleCat_pOpcycles_eq_zero_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    apply (ModuleCat.mono_iff_injective S.iCycles).1 inferInstance
    have h := congrArg (fun f : S.X₁ ⟶ S.X₂ => f a) S.toCycles_i
    change S.iCycles (S.toCycles a) = S.f a at h
    exact h.trans ha
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have h := congrArg (fun f : S.X₁ ⟶ S.X₂ => f a) S.toCycles_i
    change S.iCycles (S.toCycles a) = S.f a at h
    exact h.symm.trans (congrArg S.iCycles ha)

/-- A module map is monic on homology precisely when any source cycle mapped
to an original target boundary is an original source boundary. -/
theorem mono_homologyMap_iff_cycle_boundary_detection (φ : S ⟶ T) :
    Mono (homologyMap φ) ↔
      ∀ (x : S.cycles) (b : T.X₁), cyclesMap φ x = T.toCycles b →
        ∃ a : S.X₁, S.toCycles a = x := by
  constructor
  · intro h x b hxb
    letI := h
    apply (homologyπ_eq_zero_iff_boundary S x).1
    apply (ModuleCat.mono_iff_injective (homologyMap φ)).1 inferInstance
    have hn := congrArg (fun f : S.cycles ⟶ T.homology => f x)
      (homologyπ_naturality φ)
    change homologyMap φ (S.homologyπ x) = T.homologyπ (cyclesMap φ x) at hn
    have hb := congrArg (fun f : T.X₁ ⟶ T.homology => f b) T.toCycles_comp_homologyπ
    change T.homologyπ (T.toCycles b) = 0 at hb
    have hz := hn.trans ((congrArg T.homologyπ hxb).trans hb)
    simpa only [map_zero] using hz
  · intro h
    rw [ModuleCat.mono_iff_injective]
    have hzero : ∀ y : S.homology, homologyMap φ y = 0 → y = 0 := by
      intro y hy
      obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).1 inferInstance y
      have hn := congrArg (fun f : S.cycles ⟶ T.homology => f x)
        (homologyπ_naturality φ)
      change homologyMap φ (S.homologyπ x) = T.homologyπ (cyclesMap φ x) at hn
      have ht : T.homologyπ (cyclesMap φ x) = 0 :=
        hn.symm.trans ((congrArg (homologyMap φ) hx).trans hy)
      obtain ⟨b, hb⟩ := (homologyπ_eq_zero_iff_boundary T (cyclesMap φ x)).1 ht
      obtain ⟨a, ha⟩ := h x b hb.symm
      exact hx.symm.trans ((homologyπ_eq_zero_iff_boundary S x).2 ⟨a, ha⟩)
    intro y z hyz
    apply sub_eq_zero.mp
    apply hzero (y - z)
    change (homologyMap φ).hom (y - z) = 0
    rw [map_sub, hyz, sub_self]

end CategoryTheory.ShortComplex
