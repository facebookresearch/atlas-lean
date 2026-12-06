/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourFirstOrderRebase
import Mathlib.Tactic.Abel

/-!
# The kernel of a surjective first-order displacement rebase

A surjective simplex map kills exactly the span of differences of vertex displacement
vectors in the same fiber and coordinate direction. The displacement vector at vertex
zero is zero, so a difference with vertex zero represents a single displacement.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace PairwiseNeighbour

universe u v

variable (R : Type u) [CommRing R] (ι : Type v) {K L : SimplexCategory}

/-- The differences between vertex displacements in a common fiber of `θ`, with the same
coordinate label on both vertices. -/
def fiberDisplacementDifferences (θ : K ⟶ L) : Set ((Fin K.len × ι) →₀ R) :=
  {x | ∃ v w : Fin (K.len + 1), ∃ i : ι, θ.toOrderHom v = θ.toOrderHom w ∧
    x = displacementVector R ι K v i - displacementVector R ι K w i}

/-- A difference of displacements in a common fiber is killed by first-order rebasing. -/
theorem rebaseLinear_displacement_sub_eq_zero (θ : K ⟶ L) {v w : Fin (K.len + 1)}
    (h : θ.toOrderHom v = θ.toOrderHom w) (i : ι) :
    rebaseLinear R ι θ (displacementVector R ι K v i - displacementVector R ι K w i) = 0 := by
  rw [map_sub, rebaseLinear_displacementVector, rebaseLinear_displacementVector, h, sub_self]

/-- For a surjective simplex map, the kernel of the actual first-order displacement rebase
is the span of the same-label vertex differences in its fibers. -/
theorem ker_rebaseLinear_eq_span_fiberDifferences (θ : K ⟶ L)
    (hθ : Function.Surjective θ.toOrderHom) :
    LinearMap.ker (rebaseLinear R ι θ) =
      Submodule.span R (fiberDisplacementDifferences R ι θ) := by
  let S := Submodule.span R (fiberDisplacementDifferences R ι θ)
  apply le_antisymm
  · have : Epi θ := SimplexCategory.epi_iff_surjective.mpr hθ
    obtain ⟨⟨s, hs⟩⟩ := (isSplitEpi_of_epi θ).exists_splitEpi
    have hf (v : Fin (K.len + 1)) :
        θ.toOrderHom (s.toOrderHom (θ.toOrderHom v)) = θ.toOrderHom v :=
      SimplexCategory.congr_toOrderHom_apply hs (θ.toOrderHom v)
    let defect := LinearMap.id - rebaseLinear R ι (θ ≫ s)
    have hd (v : Fin (K.len + 1)) (i : ι) : defect (displacementVector R ι K v i) ∈ S := by
      have ha : displacementVector R ι K v i -
          displacementVector R ι K (s.toOrderHom (θ.toOrderHom v)) i ∈ S :=
        Submodule.subset_span ⟨v, s.toOrderHom (θ.toOrderHom v), i, (hf v).symm, rfl⟩
      have hb : displacementVector R ι K (s.toOrderHom (θ.toOrderHom 0)) i -
          displacementVector R ι K 0 i ∈ S :=
        Submodule.subset_span ⟨s.toOrderHom (θ.toOrderHom 0), 0, i, hf 0, rfl⟩
      convert S.add_mem ha hb using 1
      simp only [defect, LinearMap.sub_apply, LinearMap.id_apply,
        rebaseLinear_displacementVector, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
        Function.comp_apply, displacementVector_zero, sub_zero]
      abel
    have hall (x : (Fin K.len × ι) →₀ R) : defect x ∈ S := by
      induction x using Finsupp.induction_linear with
      | zero => rw [map_zero]; exact S.zero_mem
      | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
      | single bi a =>
        obtain ⟨b, i⟩ := bi
        have hsingle : Finsupp.single (b, i) a =
            a • displacementVector R ι K b.succ i := by
          rw [displacementVector_succ, Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hsingle, map_smul]
        exact S.smul_mem a (hd b.succ i)
    intro x hx
    have hx' := hall x
    change x - rebaseLinear R ι (θ ≫ s) x ∈ S at hx'
    rwa [rebaseLinear_comp, LinearMap.comp_apply, LinearMap.mem_ker.mp hx,
      map_zero, sub_zero] at hx'
  · apply Submodule.span_le.mpr
    rintro _ ⟨v, w, i, h, rfl⟩
    exact LinearMap.mem_ker.mpr (rebaseLinear_displacement_sub_eq_zero R ι θ h i)

end PairwiseNeighbour
