/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.PartitionOfUnity
import MathlibExt.Topology.BrouwerFixedPoint

/-!
# Schauder–Tychonoff fixed-point theorem

For each convex open neighborhood of zero, a partition of unity on the compact domain
turns a finite cover by translates into a map to a finite simplex. Brouwer's theorem
on that simplex gives an approximate fixed point. The set of displacements is compact,
so in the Hausdorff ambient space it contains zero. This uses neither a metric nor a
countable neighborhood basis.

## Reference

* F. Paulin, *Topologie, analyse et calcul différentiel*, §4.6, Theorem 4.26, p. 136.
-/

open Set Convexity
open scoped Topology BigOperators

namespace MathlibExt.Analysis.SchauderTychonoff

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {C : Set E}

/-- Positive weights only occur at centers whose displacement lies in `V`. -/
private theorem exists_weights [CompactSpace C] [T2Space E] {V : Set E}
    (hV : IsOpen V) (h0 : 0 ∈ V) :
    ∃ (s : Finset C) (ρ : PartitionOfUnity s C univ),
      ∀ (i : s) (y : C), ρ i y ≠ 0 → (i.1 : E) - (y : E) ∈ V := by
  classical
  let U (a : C) : Set C := {y | (a : E) - (y : E) ∈ V}
  have hopen (a : C) : IsOpen (U a) := hV.preimage (continuous_const.sub continuous_subtype_val)
  have hcover : univ ⊆ ⋃ a, U a := fun y _ ↦ mem_iUnion.mpr ⟨y, by simpa [U] using h0⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  have hfinite : univ ⊆ ⋃ i : s, U i := by
    intro y hy
    obtain ⟨a, ha, hay⟩ := mem_iUnion₂.mp (hs hy)
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, hay⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : s ↦ U i) (fun i ↦ hopen i) hfinite
  exact ⟨s, ρ, fun i y hy ↦ hρ i (subset_closure hy)⟩

variable [Module ℝ E] [ContinuousSMul ℝ E]

/-- Project the map to the simplex of partition weights and take a fixed point there. -/
private theorem exists_displacement_mem [Nonempty C] [CompactSpace C] [T2Space E]
    (hC : Convex ℝ C) (f : C → C) (hf : Continuous f) {V : Set E}
    (hV : IsOpen V) (h0 : 0 ∈ V) (hcv : Convex ℝ V) :
    ∃ x : C, (x : E) - (f x : E) ∈ V := by
  classical
  obtain ⟨s, ρ, hnear⟩ := exists_weights (C := C) hV h0
  obtain ⟨i, _⟩ := ρ.exists_pos (x := Classical.arbitrary C) (mem_univ _)
  have : Nonempty ↥s := ⟨i⟩
  let a (i : s) : E := i.1
  let b (t : StdSimplex ℝ s) : C := ⟨∑ i, t.weights i • a i,
    hC.sum_mem (fun i _ ↦ t.weights_nonneg i) t.total_of_fintype (fun i _ ↦ i.1.2)⟩
  have hb : Continuous b := by
    apply Continuous.subtype_mk
    exact continuous_finsetSum _ fun i _ ↦ (StdSimplex.continuous_weights_apply ℝ i).smul
      continuous_const
  let w (y : C) := Topology.BrouwerFixedPoint.ofFun (fun i ↦ ρ i y) (fun i ↦ ρ.nonneg i y)
    (by simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ y))
  have hw : Continuous w := Topology.BrouwerFixedPoint.continuous_of_continuous_weights
    fun i ↦ by simpa only [w, Topology.BrouwerFixedPoint.ofFun_weights] using (ρ i).continuous
  obtain ⟨t, ht⟩ := Topology.BrouwerFixedPoint.exists_fixedPoint_of_finite
    (fun t ↦ w (f (b t))) (hw.comp (hf.comp hb))
  let y := f (b t)
  have ht' (i : s) : ρ i y = t.weights i := by
    simpa only [w, Topology.BrouwerFixedPoint.ofFun_weights, y] using
      congrArg (fun u : StdSimplex ℝ s ↦ u.weights i) ht
  have hmem := hcv.finsum_mem (w := fun i ↦ t.weights i) (z := fun i ↦ a i - (y : E))
    t.weights_nonneg (by simpa only [finsum_eq_sum_of_fintype] using t.total_of_fintype)
    (fun i hi ↦ hnear i y ((ht' i).trans_ne hi))
  refine ⟨b t, ?_⟩
  simpa only [finsum_eq_sum_of_fintype, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    t.total_of_fintype, one_smul] using hmem

/-- **Schauder–Tychonoff fixed-point theorem.** Every continuous self-map of a nonempty
compact convex subset of a Hausdorff locally convex real topological vector space has a
fixed point. The subset carries the subspace topology. -/
public theorem exists_fixedPoint [T2Space E] [LocallyConvexSpace ℝ E] [CompactSpace C]
    (hne : C.Nonempty) (hC : Convex ℝ C) (f : C → C) (hf : Continuous f) :
    ∃ x : C, f x = x := by
  have : Nonempty C := hne.to_subtype
  let d (x : C) : E := (x : E) - (f x : E)
  have hd : Continuous d := continuous_subtype_val.sub (continuous_subtype_val.comp hf)
  have hcl : (0 : E) ∈ closure (range d) := by
    apply mem_closure_iff.mpr
    intro U hU h0
    obtain ⟨V, ⟨hV0, hVo, hVcv⟩, hVU⟩ :=
      (LocallyConvexSpace.convex_open_basis_zero ℝ E).mem_iff.mp (hU.mem_nhds h0)
    obtain ⟨x, hx⟩ := exists_displacement_mem hC f hf hVo hV0 hVcv
    exact ⟨d x, hVU hx, x, rfl⟩
  rw [(isCompact_range hd).isClosed.closure_eq] at hcl
  obtain ⟨x, hx⟩ := hcl
  exact ⟨x, Subtype.ext (sub_eq_zero.mp hx).symm⟩

end MathlibExt.Analysis.SchauderTychonoff
