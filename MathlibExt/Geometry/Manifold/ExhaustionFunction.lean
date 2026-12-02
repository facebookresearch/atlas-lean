/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Topology.Compactness.SigmaCompact

import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth exhaustion functions and the extension lemma for smooth functions

Let `M` be a Hausdorff σ-compact manifold, possibly with boundary or corners, modelled on a
finite-dimensional real normed space. This file proves two consequences of smooth partitions of
unity.

* `exists_contMDiff_pos_isCompact_preimage_Iic`: `M` carries a smooth function `f : M → ℝ` that
  is everywhere positive and whose sublevel sets `f ⁻¹' Iic c` are all compact.
* `exists_contMDiff_eqOn_tsupport_subset`: let `A ⊆ M` be closed and `U ⊇ A` open, and let
  `f : M → F` take values in a real normed space. Suppose that each point of `A` has a
  neighbourhood `W` and a map `g`, `Cⁿ` on `W`, with `g = f` on `W ∩ A`. Then there is a `Cⁿ` map
  `M → F` that equals `f` on `A` and whose topological support lies in `U`.

The hypothesis of the second statement is stated directly rather than as `ContMDiffOn n f A`:
for a set `A` that is not open, `ContMDiffOn` asks for derivatives within `A` only, which is a
different notion.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Lemma 2.26 and
  Proposition 2.28.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter Function
open scoped Topology Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

variable (I M) in
/-- **Smooth exhaustion functions.** Let `M` be a Hausdorff σ-compact manifold, possibly with
boundary or corners, modelled on a finite-dimensional real normed space. Then there is a smooth
function `f : M → ℝ` with `0 < f x` for every `x` and with every sublevel set `f ⁻¹' Iic c`
compact. -/
theorem exists_contMDiff_pos_isCompact_preimage_Iic :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ (∀ x, 0 < f x) ∧ ∀ c : ℝ, IsCompact (f ⁻¹' Iic c) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let K := CompactExhaustion.choice M
  set U : ℕ → Set M := fun j ↦ interior (K (j + 1))
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U
    (fun _ ↦ isOpen_interior) fun x _ ↦ mem_iUnion.mpr
      ⟨K.find x, K.subset_interior_succ _ (K.mem_find x)⟩
  set f : M → ℝ := fun x ↦ ∑ᶠ j : ℕ, ρ j x • ((j : ℝ) + 1)
  have hfin : ∀ x, (support fun j ↦ ρ j x).Finite := fun x ↦ ρ.locallyFinite.point_finite x
  have hsupp : ∀ (x : M) (a : ℕ → ℝ), (support fun j ↦ ρ j x • a j) ⊆ support fun j ↦ ρ j x :=
    fun x a j hj ↦ fun h ↦ hj (by simp [h])
  have hfin' : ∀ x, (support fun j : ℕ ↦ ρ j x • ((j : ℝ) + 1)).Finite := fun x ↦
    (hfin x).subset (hsupp x _)
  have hsmooth : ContMDiff I 𝓘(ℝ) ∞ f :=
    ρ.contMDiff_finsum_smul fun _ _ _ ↦ contMDiffAt_const
  -- `f x` is at least `N + 1` times the mass of the partition at indices `≥ N`
  have hlower : ∀ (N : ℕ) (x : M), (∀ j < N, ρ j x = 0) → (N : ℝ) + 1 ≤ f x := by
    intro N x hN
    calc (N : ℝ) + 1 = ∑ᶠ j : ℕ, ρ j x • ((N : ℝ) + 1) := by
          rw [← finsum_smul, ρ.sum_eq_one (mem_univ x), one_smul]
      _ ≤ f x := by
          refine finsum_le_finsum ((hfin x).subset (hsupp x _)) (hfin' x)
            fun j ↦ ?_
          rcases lt_or_ge j N with hj | hj
          · simp [hN j hj]
          · exact smul_le_smul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hj 1)
              (ρ.nonneg j x)
  refine ⟨f, hsmooth, fun x ↦ (zero_lt_one.trans_le (by simpa using hlower 0 x (by simp))), ?_⟩
  intro c
  obtain ⟨N, hN⟩ := exists_nat_gt c
  refine (K.isCompact N).of_isClosed_subset (isClosed_Iic.preimage hsmooth.continuous) ?_
  intro x hx
  by_contra hxK
  have hzero : ∀ j < N, ρ j x = 0 := fun j hj ↦
    notMem_support.mp fun h ↦ hxK <| K.subset (Nat.succ_le_of_lt hj)
      (interior_subset (hρ j (subset_tsupport _ h)))
  have := hlower N x hzero
  simp only [mem_preimage, mem_Iic] at hx
  linarith

variable (I) in
/-- **Extension lemma for smooth functions.** Let `M` be a Hausdorff σ-compact manifold, possibly
with boundary or corners, modelled on a finite-dimensional real normed space, let `A ⊆ M` be
closed and `U ⊆ M` open with `A ⊆ U`, and let `f : M → F` take values in a real normed space.
Suppose that for every `p ∈ A` there are a neighbourhood `W` of `p` and a map `g : M → F` that is
`Cⁿ` on `W` and equal to `f` on `W ∩ A`. Then there is a `Cⁿ` map `f' : M → F` with `f' = f` on
`A` and `tsupport f' ⊆ U`. -/
theorem exists_contMDiff_eqOn_tsupport_subset {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ∞} {A U : Set M} (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U)
    {f : M → F}
    (hf : ∀ p ∈ A, ∃ W ∈ 𝓝 p, ∃ g : M → F, ContMDiffOn I 𝓘(ℝ, F) n g W ∧ EqOn g f (W ∩ A)) :
    ∃ f' : M → F, ContMDiff I 𝓘(ℝ, F) n f' ∧ EqOn f' f A ∧ tsupport f' ⊆ U := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- a smooth extension of `f` from `A` to all of `M`
  set t : M → Set F := fun x ↦ if x ∈ A then {f x} else univ
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local I (t := t) (n := n)
    (fun x ↦ by by_cases hx : x ∈ A <;> simp [t, hx, convex_singleton, convex_univ])
    (fun x ↦ by
      by_cases hx : x ∈ A
      · obtain ⟨W, hW, g, hg, hgf⟩ := hf x hx
        refine ⟨W, hW, g, hg, fun y hy ↦ ?_⟩
        by_cases hyA : y ∈ A
        · simpa [t, hyA] using hgf ⟨hy, hyA⟩
        · simp [t, hyA]
      · exact ⟨Aᶜ, hA.isOpen_compl.mem_nhds hx, fun _ ↦ 0, contMDiffOn_const,
          fun y hy ↦ by simp [t, show y ∉ A from hy]⟩)
  have hGA : EqOn G f A := fun x hx ↦ by simpa [t, hx] using hG x
  -- a smooth cut-off equal to `1` on `A` with topological support in `U`
  obtain ⟨V, hVo, hAV, hVU⟩ := normal_exists_closure_subset hA hU hAU
  obtain ⟨ψ, hψ0, hψ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed I (n := n)
    hVo.isClosed_compl hA (disjoint_compl_left_iff_subset.mpr hAV)
  refine ⟨fun x ↦ ψ x • G x, ψ.contMDiff.smul G.contMDiff, fun x hx ↦ ?_, ?_⟩
  · simp [hψ1 hx, hGA hx]
  · refine (closure_mono fun x hx ↦ ?_).trans hVU
    by_contra hxV
    exact hx (by simp [hψ0 hxV])
