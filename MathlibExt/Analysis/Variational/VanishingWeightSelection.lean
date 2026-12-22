/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Selection by a vanishing secondary weight

Only eventual comparison with each fixed competitor is needed. The comparison need not hold
simultaneously for all competitors at any one index. Near each cluster point, lower
semicontinuity supplies the lower bound needed for the secondary objective.
-/

public section

open Set Filter Topology

namespace MathlibExt.Analysis.Variational

variable {X ι : Type*} [TopologicalSpace X] {l : Filter ι}
  {f g : X → ℝ} {u : ι → X} {w e : ι → ℝ}

/-- Let `p` be a cluster point along `l` of candidates `u i`, and suppose the real objectives
`f` and `g` are lower semicontinuous at `p`. If the positive weights `w i` tend to zero and,
against each fixed competitor, the weighted objective `f + w i * g` is eventually minimized
up to `w i * e i` with `e i` tending to zero, then `p` minimizes `f` and minimizes `g` among
all minimizers of `f`. -/
theorem lexicographic_min_of_vanishing_weight {p : X}
    (hp : MapClusterPt p l u) (hf : LowerSemicontinuousAt f p) (hg : LowerSemicontinuousAt g p)
    (hw : ∀ᶠ i in l, 0 < w i) (hw0 : Tendsto w l (𝓝 0)) (he : Tendsto e l (𝓝 0))
    (hcmp : ∀ y, ∀ᶠ i in l, f (u i) + w i * g (u i) ≤ f y + w i * (g y + e i)) :
    IsMinOn f univ p ∧ IsMinOn g {x | IsMinOn f univ x} p := by
  have primary : IsMinOn f univ p := by
    refine isMinOn_iff.mpr fun y _ => ?_
    by_contra! hlt
    obtain ⟨a, hya, hap⟩ := exists_between hlt
    have near : ∀ᶠ x in 𝓝 p, a < f x ∧ g p - 1 < g x :=
      (hf a hap).and (hg _ (sub_lt_self _ zero_lt_one))
    have lim : Tendsto (fun i => f y + w i * (g y + e i - (g p - 1))) l (𝓝 (f y)) := by
      simpa using (hw0.mul ((he.const_add (g y)).sub_const (g p - 1))).const_add (f y)
    obtain ⟨i, ⟨hfi, hgi⟩, hwi, hi, hi'⟩ := ((hp.frequently near).and_eventually
      (hw.and ((hcmp y).and (lim.eventually_lt_const hya)))).exists
    linarith [mul_lt_mul_of_pos_left hgi hwi]
  refine ⟨primary, isMinOn_iff.mpr fun y hy => ?_⟩
  by_contra! hlt
  obtain ⟨a, hya, hap⟩ := exists_between hlt
  have near : ∀ᶠ x in 𝓝 p, a < g x := hg a hap
  have lim : Tendsto (fun i => g y + e i) l (𝓝 (g y)) := by
    simpa using he.const_add (g y)
  obtain ⟨i, hgi, hwi, hi, hi'⟩ := ((hp.frequently near).and_eventually
    (hw.and ((hcmp y).and (lim.eventually_lt_const hya)))).exists
  have hfy := isMinOn_iff.mp (show IsMinOn f univ y from hy) (u i) (mem_univ _)
  exact (not_lt_of_ge hi) (add_lt_add_of_le_of_lt hfy
    (mul_lt_mul_of_pos_left (hi'.trans hgi) hwi))

/-- For lower semicontinuous real objectives, suppose the candidates eventually lie in a
compact set `K` and any lexicographic minimizer in `K` equals `p`. With eventually positive
weights tending to zero and eventual comparisons against each fixed competitor up to the
weight times a vanishing error, the candidates converge to `p` along the given filter. -/
theorem tendsto_of_unique_lexicographic_min {K : Set X} {p : X}
    (hK : IsCompact K) (hu : ∀ᶠ i in l, u i ∈ K)
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hw : ∀ᶠ i in l, 0 < w i) (hw0 : Tendsto w l (𝓝 0)) (he : Tendsto e l (𝓝 0))
    (hcmp : ∀ y, ∀ᶠ i in l, f (u i) + w i * g (u i) ≤ f y + w i * (g y + e i))
    (hunique : ∀ x ∈ K, IsMinOn f univ x → IsMinOn g {y | IsMinOn f univ y} x → x = p) :
    Tendsto u l (𝓝 p) := by
  apply hK.tendsto_nhds_of_unique_mapClusterPt hu
  intro x hx hcl
  obtain ⟨h₁, h₂⟩ := lexicographic_min_of_vanishing_weight hcl (hf x) (hg x) hw hw0 he hcmp
  exact hunique x hx h₁ h₂

end MathlibExt.Analysis.Variational
