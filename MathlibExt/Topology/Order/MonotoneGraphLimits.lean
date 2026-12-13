/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.UnitInterval
public import Mathlib.Order.Preorder.Chain
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Hausdorff limits of increasing interval graphs

Vertical segments can appear in a Hausdorff limit even though each approximant has a
single value at every input. In the unit square, the limits of graphs of order isomorphisms
are exactly the closed coordinatewise chains that meet every antidiagonal. The average of
the two coordinates parametrizes each such chain uniquely. Tilting both coordinates toward
that parameter produces the approximating order isomorphisms.
-/

public section

open Set Metric Filter Function
open scoped Topology unitInterval ENNReal

namespace MathlibExt.MonotoneGraphs

/-- **Antidiagonal level of a point in the unit square.**
The level of $(x,y)\in[0,1]^2$ is $(x+y)/2$, again in the unit interval. Two points have the
same level precisely when they belong to the same line of slope $-1$.

Source: defined here. -/
@[expose] noncomputable def level (p : I × I) : I :=
  ⟨((p.1 : ℝ) + p.2) / 2, by constructor <;> linarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2]⟩

private lemma level_dist (p q : I × I) : dist (level p) (level q) ≤ dist p q := by
  have hx : |(p.1 : ℝ) - q.1| ≤ dist p q := le_max_left ..
  have hy : |(p.2 : ℝ) - q.2| ≤ dist p q := le_max_right ..
  change |((p.1 : ℝ) + p.2) / 2 - ((q.1 : ℝ) + q.2) / 2| ≤ _
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hx).1, (abs_le.mp hy).1],
    by linarith [(abs_le.mp hx).2, (abs_le.mp hy).2]⟩

private lemma ordered_dist {p q : I × I} (h : p ≤ q) : dist p q ≤ 2 * dist (level p) (level q) := by
  have a : (p.1 : ℝ) ≤ q.1 := h.1
  have b : (p.2 : ℝ) ≤ q.2 := h.2
  change max |(p.1 : ℝ) - q.1| |(p.2 : ℝ) - q.2| ≤
    2 * |((p.1 : ℝ) + p.2) / 2 - ((q.1 : ℝ) + q.2) / 2|
  rw [abs_of_nonpos (sub_nonpos.mpr a), abs_of_nonpos (sub_nonpos.mpr b),
    abs_of_nonpos (by linarith)]; exact max_le (by linarith) (by linarith)

private lemma coord_order {p q : I × I} (h : p ≤ q ∨ q ≤ p) (m : level p ≤ level q) : p ≤ q := by
  rcases h with h | h; · exact h
  have a : (q.1 : ℝ) ≤ p.1 := h.1
  have b : (q.2 : ℝ) ≤ p.2 := h.2
  change ((p.1 : ℝ) + p.2) / 2 ≤ ((q.1 : ℝ) + q.2) / 2 at m
  exact ⟨show (p.1 : ℝ) ≤ q.1 by linarith, show (p.2 : ℝ) ≤ q.2 by linarith⟩

/-- **Every full antidiagonal chain has a unique normalized monotone parametrization.**
If a subset of the unit square is a chain in the coordinatewise order and meets every level
$(x+y)/2=t$, there is a unique monotone parametrization onto it with level $t$ at time $t$.
The parametrization is $2$-Lipschitz for the maximum metric. No closedness assumption is needed.

Source: proved here. -/
theorem unique_parametrization {K : Set (I × I)} (chain : IsChain (· ≤ ·) K)
    (full : ∀ t : I, ∃ z ∈ K, level z = t) :
    ∃! q : I → I × I, range q = K ∧ (∀ t, level (q t) = t) ∧ Monotone q ∧ LipschitzWith 2 q := by
  choose q mem lev using full
  have same {p z : I × I} (hp : p ∈ K) (hz : z ∈ K) (eq : level p = level z) : p = z :=
    le_antisymm (coord_order (chain.total hp hz) eq.le) (coord_order (chain.total hz hp) eq.ge)
  have rng : range q = K := by
    apply Subset.antisymm (range_subset_iff.mpr mem); intro z hz
    exact ⟨level z, same (mem _) hz (lev _)⟩
  have mono : Monotone q := fun x y xy ↦ coord_order (chain.total (mem x) (mem y)) (by simpa [lev])
  refine ⟨q, ⟨rng, lev, mono, LipschitzWith.of_dist_le_mul fun s t ↦ ?_⟩, ?_⟩
  · rcases le_total s t with st | ts
    · simpa only [lev, NNReal.coe_ofNat] using ordered_dist (mono st)
    · simpa only [lev, NNReal.coe_ofNat, dist_comm (q t) (q s), dist_comm t s] using
        ordered_dist (mono ts)
  · rintro g ⟨hg, hl, _, _⟩; funext t
    exact same (hg ▸ mem_range_self t) (mem t) ((hl t).trans (lev t).symm)

private lemma nearer_at_level {p u v : I × I} (same : level p = level u)
    (comp : u ≤ v ∨ v ≤ u) : dist p u ≤ dist p v := by
  have eq := congrArg Subtype.val same
  change ((p.1 : ℝ) + p.2) / 2 = ((u.1 : ℝ) + u.2) / 2 at eq
  have rev : (p.2 : ℝ) - u.2 = -((p.1 : ℝ) - u.1) := by linarith
  change max |(p.1 : ℝ) - u.1| |(p.2 : ℝ) - u.2| ≤
    max |(p.1 : ℝ) - v.1| |(p.2 : ℝ) - v.2|
  rw [rev, abs_neg, max_self]
  rcases le_total (p.1 : ℝ) u.1 with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    rcases comp with hu | hv
    · have a : (u.1 : ℝ) ≤ v.1 := hu.1
      exact le_trans (by linarith [neg_le_abs ((p.1 : ℝ) - v.1)]) (le_max_left ..)
    · have a : (v.2 : ℝ) ≤ u.2 := hv.2
      exact le_trans (by linarith [le_abs_self ((p.2 : ℝ) - v.2)]) (le_max_right ..)
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    rcases comp with hu | hv
    · have a : (u.2 : ℝ) ≤ v.2 := hu.2
      exact le_trans (by linarith [neg_le_abs ((p.2 : ℝ) - v.2)]) (le_max_right ..)
    · have a : (v.1 : ℝ) ≤ u.1 := hv.1
      exact le_trans (by linarith [le_abs_self ((p.1 : ℝ) - v.1)]) (le_max_left ..)

/-- **Matching antidiagonal levels computes the exact Hausdorff distance to a chain.**
Consider two families of points in the unit square indexed by the same linear order. Suppose
that corresponding points have equal coordinate sums and that the second family is nondecreasing
in both coordinates. In the maximum metric, the Hausdorff distance between the two ranges is
the supremum of the distances between corresponding points. The first family need not be ordered.

Source: proved here. -/
theorem hausdorff_eq_synchronized {ι : Type*} [LinearOrder ι] {q r : ι → I × I}
    (hr : Monotone r) (same : ∀ t, level (q t) = level (r t)) :
    hausdorffEDist (range q) (range r) = ⨆ t, edist (q t) (r t) := by
  have bound (t : ι) := le_iSup (fun s : ι ↦ edist (q s) (r s)) t
  apply le_antisymm
  · apply hausdorffEDist_le_of_mem_edist
    · rintro _ ⟨t, rfl⟩; exact ⟨r t, mem_range_self t, bound t⟩
    · rintro _ ⟨t, rfl⟩; exact ⟨q t, mem_range_self t, (edist_comm ..).le.trans (bound t)⟩
  · apply iSup_le; intro t
    apply le_trans _ (infEDist_le_hausdorffEDist_of_mem (mem_range_self (f := q) t))
    apply le_infEDist.mpr; rintro _ ⟨s, rfl⟩; rw [edist_dist, edist_dist]
    apply ENNReal.ofReal_le_ofReal; apply nearer_at_level (same t)
    exact (le_total t s).elim (fun h ↦ Or.inl (hr h)) (fun h ↦ Or.inr (hr h))

private noncomputable def blend (e : I) (x t : I) : I :=
  ⟨(1 - (e : ℝ)) * x + e * t, by
    have a := sub_nonneg.mpr e.2.2; have b := e.2.1
    exact ⟨add_nonneg (mul_nonneg a x.2.1) (mul_nonneg b t.2.1), by
      linarith [mul_le_of_le_one_right a x.2.2, mul_le_of_le_one_right b t.2.2]⟩⟩

private lemma blend_dist (e x t : I) : dist (blend e x t) x ≤ (e : ℝ) := by
  change |(1 - (e : ℝ)) * x + e * t - x| ≤ _
  rw [show (1 - (e : ℝ)) * x + e * t - x = e * ((t : ℝ) - x) by ring, abs_mul,
    abs_of_nonneg e.2.1]; apply mul_le_of_le_one_right e.2.1
  exact abs_le.mpr ⟨by linarith [t.2.1, x.2.2], by linarith [t.2.2, x.2.1]⟩

private lemma blend_iso (e : I) (he : 0 < (e : ℝ)) (u : I → I) (hu : Monotone u)
    (hc : Continuous u) (h0 : u 0 = 0) (h1 : u 1 = 1) :
    ∃ a : I ≃o I, ∀ t, a t = blend e (u t) t := by
  let v t := blend e (u t) t
  have strict : StrictMono v := by
    intro s t h; have A : (u s : ℝ) ≤ u t := hu h.le
    have B : (s : ℝ) < t := h
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left A (sub_nonneg.mpr e.2.2))
      (mul_lt_mul_of_pos_left B he)
  have cv : Continuous v := by dsimp [v, blend]; fun_prop
  have onto : Surjective v := by
    intro z; apply intermediate_value_univ (0 : I) 1 cv
    have z0 : v 0 = 0 := by apply Subtype.ext; simp [v, blend, h0]
    have z1 : v 1 = 1 := by apply Subtype.ext; simp [v, blend, h1]
    rw [z0, z1]; exact ⟨bot_le, le_top⟩
  exact ⟨strict.orderIsoOfSurjective v onto, fun _ ↦ rfl⟩

/-- **A full chain in the unit square admits increasing graph approximants at every scale.**
Given a coordinatewise chain meeting each antidiagonal and $0<e\le1$, there is an increasing
homeomorphism of $[0,1]$ whose graph is within Hausdorff distance $e$ of the chain in the
maximum metric. Vertical as well as horizontal segments are allowed in the chain.

Source: proved here. -/
theorem approximate_chain {K : Set (I × I)} (chain : IsChain (· ≤ ·) K)
    (full : ∀ t : I, ∃ z ∈ K, level z = t) (e : I) (he : 0 < (e : ℝ)) :
    ∃ a : I ≃o I, hausdorffEDist (range fun x ↦ (x, a x)) K ≤ ENNReal.ofReal (e : ℝ) := by
  obtain ⟨q, ⟨rng, hl, hm, hLip⟩, _⟩ := unique_parametrization chain full
  have at0 := congrArg Subtype.val (hl 0); have at1 := congrArg Subtype.val (hl 1)
  change (((q 0).1 : ℝ) + (q 0).2) / 2 = 0 at at0
  change (((q 1).1 : ℝ) + (q 1).2) / 2 = 1 at at1
  have end0 : q 0 = (0, 0) := by
    apply Prod.ext <;> apply Subtype.ext
    · change ((q 0).1 : ℝ) = 0; linarith [(q 0).1.2.1, (q 0).2.2.1]
    · change ((q 0).2 : ℝ) = 0; linarith [(q 0).1.2.1, (q 0).2.2.1]
  have end1 : q 1 = (1, 1) := by
    apply Prod.ext <;> apply Subtype.ext
    · change ((q 1).1 : ℝ) = 1; linarith [(q 1).1.2.2, (q 1).2.2.2]
    · change ((q 1).2 : ℝ) = 1; linarith [(q 1).1.2.2, (q 1).2.2.2]
  obtain ⟨u, hu⟩ := blend_iso e he (fun t ↦ (q t).1) (fun _ _ h ↦ (hm h).1)
    hLip.continuous.fst (congrArg Prod.fst end0) (congrArg Prod.fst end1)
  obtain ⟨v, hv⟩ := blend_iso e he (fun t ↦ (q t).2) (fun _ _ h ↦ (hm h).2)
    hLip.continuous.snd (congrArg Prod.snd end0) (congrArg Prod.snd end1)
  let a := u.symm.trans v
  have point (t : I) : (u t, v t) ∈ range fun x ↦ (x, a x) := ⟨u t, by simp [a]⟩
  have bd (t : I) : edist (u t, v t) (q t) ≤ ENNReal.ofReal (e : ℝ) := by
    rw [edist_dist]; apply ENNReal.ofReal_le_ofReal; rw [Prod.dist_eq, hu, hv]
    exact max_le (blend_dist ..) (blend_dist ..)
  refine ⟨a, hausdorffEDist_le_of_mem_edist ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩; obtain ⟨t, rfl⟩ := u.surjective x
    exact ⟨q t, rng ▸ mem_range_self t, by simpa [a] using bd t⟩
  · intro z hz; rw [← rng] at hz; obtain ⟨t, rfl⟩ := hz
    exact ⟨_, point t, (edist_comm ..).le.trans (bd t)⟩

private lemma near_point {A B : Set (I × I)} {ε : ℝ} (he : 0 < ε)
    (h : hausdorffEDist A B < ENNReal.ofReal ε) {z} (hz : z ∈ A) : ∃ w ∈ B, dist z w < ε := by
  obtain ⟨w, hw, d⟩ := exists_edist_lt_of_hausdorffEDist_lt hz h
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff he] at d
  exact ⟨w, hw, d⟩

private lemma graph_full (a : I ≃o I) (t : I) : ∃ x, level (x, a x) = t := by
  apply intermediate_value_univ (0 : I) 1
    (show Continuous (fun x ↦ level (x, a x)) by unfold level; fun_prop)
  have end0 : a 0 = 0 := a.map_bot
  have end1 : a 1 = 1 := a.map_top
  have z0 : level (0, a 0) = 0 := by apply Subtype.ext; simp [level, end0]
  have z1 : level (1, a 1) = 1 := by apply Subtype.ext; norm_num [level, end1]
  rw [z0, z1]; exact ⟨bot_le, le_top⟩

/-- **Closed Hausdorff limits of increasing interval graphs are exactly full antidiagonal chains.**
A closed subset of the unit square is a Hausdorff limit of graphs of increasing homeomorphisms
of $[0,1]$ if and only if its points are pairwise comparable coordinatewise and it intersects
every antidiagonal level $(x+y)/2=t$ for $t\in[0,1]$. Hausdorff distance uses the maximum metric.

Source: proved here. -/
theorem graph_limit_iff {K : Set (I × I)} (hK : IsClosed K) :
    (∃ a : ℕ → I ≃o I, Tendsto (fun n ↦ hausdorffEDist (range fun x ↦ (x, a n x)) K)
      atTop (𝓝 0)) ↔ IsChain (· ≤ ·) K ∧ ∀ t : I, ∃ z ∈ K, level z = t := by
  constructor
  · rintro ⟨a, h⟩
    have close (ε : ℝ) (he : 0 < ε) := (h.eventually_lt_const (ENNReal.ofReal_pos.mpr he)).exists
    constructor
    · intro p hp q hq _
      let C := {z : (I × I) × (I × I) | z.1 ≤ z.2} ∪ {z | z.2 ≤ z.1}
      have closed : IsClosed C := (isClosed_le continuous_fst continuous_snd).union
        (isClosed_le continuous_snd continuous_fst)
      change (p, q) ∈ C; rw [← closed.closure_eq]; apply Metric.mem_closure_iff.mpr; intro ε hε
      obtain ⟨n, hn⟩ := close ε hε; rw [hausdorffEDist_comm] at hn
      obtain ⟨_, ⟨x, rfl⟩, dx⟩ := near_point hε hn hp
      obtain ⟨_, ⟨y, rfl⟩, dy⟩ := near_point hε hn hq
      refine ⟨((x, a n x), (y, a n y)), ?_, max_lt dx dy⟩
      rcases le_total x y with xy | yx
      · exact Or.inl ⟨xy, (a n).monotone xy⟩
      · exact Or.inr ⟨yx, (a n).monotone yx⟩
    · intro t; change t ∈ level '' K
      have closed := (hK.isCompact.image (show Continuous level by unfold level; fun_prop)).isClosed
      rw [← closed.closure_eq]; apply Metric.mem_closure_iff.mpr; intro ε hε
      obtain ⟨n, hn⟩ := close ε hε; obtain ⟨x, hx⟩ := graph_full (a n) t
      obtain ⟨z, hz, dz⟩ := near_point hε hn (mem_range_self x)
      exact ⟨level z, ⟨z, hz, rfl⟩, hx ▸ (level_dist _ _).trans_lt dz⟩
  · rintro ⟨hc, hf⟩
    let e (n : ℕ) : I := ⟨1 / ((n : ℝ) + 1), by
      constructor
      · positivity
      · apply (div_le_one₀ (by positivity)).mpr; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
    have pos (n : ℕ) : 0 < (e n : ℝ) := by dsimp [e]; positivity
    choose a ha using fun n ↦ approximate_chain hc hf (e n) (pos n)
    refine ⟨a, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall ha)⟩
    simpa only [e, ENNReal.ofReal_zero] using
      (ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))

end MathlibExt.MonotoneGraphs
