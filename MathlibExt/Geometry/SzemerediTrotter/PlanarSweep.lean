/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.ReduceModChar

/-!
# Sparse edge bound for crossing-free straight-line drawings, by a sweep

A `SweepDrawing` is a finite set of points with distinct abscissae together with straight
segments between them that meet only at vertices. Sweeping from left to right, every edge is
charged either to the first edge leaving its starting vertex or to one of the two sides of a gap
between consecutive edges leaving that vertex, and each vertex is charged at most three times.
This gives `PlanarSweep.SweepDrawing.card_edges_le_three_mul`: such a drawing has at most three
times as many edges as vertices. No Euler formula is used.
-/

@[expose] public section

namespace MathlibExt.Geometry.SzemerediTrotter

section

noncomputable section

open Function Set

namespace PlanarSweep

/-- The shear changes abscissae while keeping heights fixed. -/
def shear (k : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 + k * p.2, p.2)
  map_add' a b := by
    apply Prod.ext
    · change a.1 + b.1 + k * (a.2 + b.2) = a.1 + k * a.2 + (b.1 + k * b.2)
      ring
    · rfl
  map_smul' r a := by
    apply Prod.ext
    · change r * a.1 + k * (r * a.2) = r * (a.1 + k * a.2)
      ring
    · rfl

theorem shear_injective (k : ℝ) : Injective (shear k) := by
  intro a b h
  have hy := congrArg (fun q : ℝ × ℝ => q.2) h
  change a.2 = b.2 at hy
  have hx : a.1 + k * a.2 = b.1 + k * b.2 := congrArg Prod.fst h
  rw [hy] at hx
  exact Prod.ext (add_right_cancel hx) hy

theorem shear_image_segment (k : ℝ) (a b : ℝ × ℝ) :
    shear k '' segment ℝ a b = segment ℝ (shear k a) (shear k b) :=
  image_segment ℝ (shear k).toAffineMap a b

/-- For a finite family of vertices at distinct points of the plane (`point` is injective), some
horizontal shear `(x, y) ↦ (x + k * y, y)` makes the abscissae of the vertices pairwise distinct.
Both qualifications matter: two labels at the same point cannot be separated, and each shear
identifies the abscissae of some pairs of points of the plane (for parameter `k`, of `(0, 0)` and
`(-k, 1)`), so it is the finiteness of the family that provides a good `k`. -/
theorem exists_separating_shear {V : Type*} [Finite V] {point : V → ℝ × ℝ}
    (hinj : Injective point) :
    ∃ k : ℝ, Injective (fun v => (point v).1 + k * (point v).2) := by
  let bad (uv : V × V) := ((point uv.2).1 - (point uv.1).1) /
    ((point uv.1).2 - (point uv.2).2)
  obtain ⟨k, hk⟩ := (finite_range bad).exists_notMem
  refine ⟨k, fun u v h => ?_⟩
  by_cases hy : (point u).2 = (point v).2
  · apply hinj (Prod.ext ?_ hy)
    dsimp only at h
    rw [hy] at h
    linarith
  · exfalso
    apply hk
    refine ⟨(u, v), ?_⟩
    dsimp [bad] at h ⊢
    apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
    linarith

/-- The height at abscissa `x` of the line through `a` and `b`, when the abscissae of `a` and `b`
differ. If `a.1 = b.1` the line is vertical and has no point at a different abscissa; the formula
divides by zero, and `height a b x = a.2` for every `x`. -/
def height (a b : ℝ × ℝ) (x : ℝ) : ℝ :=
  a.2 + ((x - a.1) / (b.1 - a.1)) * (b.2 - a.2)

theorem height_continuous (a b : ℝ × ℝ) : Continuous (height a b) := by
  unfold height
  fun_prop

theorem point_height_mem_segment {a b : ℝ × ℝ} (hab : a.1 < b.1)
    {x : ℝ} (hax : a.1 ≤ x) (hxb : x ≤ b.1) :
    (x, height a b x) ∈ segment ℝ a b := by
  let t := (x - a.1) / (b.1 - a.1)
  have hden := sub_pos.mpr hab
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hax) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hxb _)
  rw [segment_eq_image ℝ a b]
  refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
  apply Prod.ext
  · change (1 - t) * a.1 + t * b.1 = x
    have ht : t * (b.1 - a.1) = x - a.1 := div_mul_cancel₀ _ hden.ne'
    linarith
  · change (1 - t) * a.2 + t * b.2 = a.2 + t * (b.2 - a.2)
    ring

theorem eq_height_of_mem_segment {a b q : ℝ × ℝ} (hab : a.1 < b.1)
    (hq : q ∈ segment ℝ a b) : q.2 = height a b q.1 := by
  rw [segment_eq_image ℝ a b] at hq
  obtain ⟨t, _, rfl⟩ := hq
  have ht : ((1 - t) * a.1 + t * b.1 - a.1) / (b.1 - a.1) = t := by
    apply (div_eq_iff (sub_ne_zero.mpr hab.ne')).mpr
    ring
  change (1 - t) * a.2 + t * b.2 =
    a.2 + (((1 - t) * a.1 + t * b.1 - a.1) / (b.1 - a.1)) * (b.2 - a.2)
  rw [ht]
  ring

/-- If the lines through `a, b` and through `c, d` have different heights at every abscissa of the
common open span `(max a.1 c.1, min b.1 d.1)`, then their vertical order is the same at every
abscissa of that span. -/
theorem height_lt_of_height_lt {a b c d : ℝ × ℝ} {x y : ℝ}
    (hx : x ∈ Ioo (max a.1 c.1) (min b.1 d.1))
    (hy : y ∈ Ioo (max a.1 c.1) (min b.1 d.1))
    (hsep : ∀ z ∈ Ioo (max a.1 c.1) (min b.1 d.1), height a b z ≠ height c d z)
    (hlt : height a b x < height c d x) :
    height a b y < height c d y := by
  by_contra! hle
  let f z := height a b z - height c d z
  have hf : Continuous f := (height_continuous a b).sub (height_continuous c d)
  have hfx : f x ≤ 0 := sub_nonpos.mpr hlt.le
  have hfy : 0 ≤ f y := sub_nonneg.mpr hle
  by_cases hxy : x ≤ y
  · obtain ⟨z, hz, he⟩ :=
      intermediate_value_Icc hxy hf.continuousOn ⟨hfx, hfy⟩
    exact hsep z ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩ (sub_eq_zero.mp he)
  · have hyx := le_of_not_ge hxy
    obtain ⟨z, hz, he⟩ :=
      intermediate_value_Icc' hyx hf.continuousOn ⟨hfx, hfy⟩
    exact hsep z ⟨hy.1.trans_le hz.1, hz.2.trans_lt hx.2⟩ (sub_eq_zero.mp he)

end PlanarSweep



end

end

section

noncomputable section

open Set

namespace PlanarSweep

/-- An edge oriented in the direction of increasing abscissa. -/
structure SweepEdge where
  start : ℝ × ℝ
  finish : ℝ × ℝ
  forward : start.1 < finish.1

namespace SweepEdge

def slope (e : SweepEdge) : ℝ :=
  (e.finish.2 - e.start.2) / (e.finish.1 - e.start.1)

def atHeight (e : SweepEdge) : ℝ → ℝ := height e.start e.finish

theorem atHeight_eq (e : SweepEdge) (x : ℝ) :
    e.atHeight x = e.start.2 + (x - e.start.1) * e.slope := by
  simp only [atHeight, height, slope, div_eq_mul_inv]
  ring

@[simp] theorem atHeight_start (e : SweepEdge) : e.atHeight e.start.1 = e.start.2 := by
  simp [atHeight_eq]

@[simp] theorem atHeight_finish (e : SweepEdge) : e.atHeight e.finish.1 = e.finish.2 := by
  unfold atHeight height
  rw [div_self (sub_ne_zero.mpr e.forward.ne'), one_mul, add_sub_cancel]

theorem continuous_atHeight (e : SweepEdge) : Continuous e.atHeight :=
  height_continuous e.start e.finish

theorem atHeight_mem_segment (e : SweepEdge) {x : ℝ}
    (hx : x ∈ Icc e.start.1 e.finish.1) :
    (x, e.atHeight x) ∈ segment ℝ e.start e.finish :=
  point_height_mem_segment e.forward hx.1 hx.2

end SweepEdge

/-- At the left endpoint of an overlap, strict separation may become equality. -/
theorem height_le_at_left {e f : SweepEdge} {l x : ℝ} (hlx : l < x)
    (hsep : ∀ z ∈ Ioc l x, e.atHeight z ≠ f.atHeight z)
    (horder : e.atHeight x < f.atHeight x) :
    e.atHeight l ≤ f.atHeight l := by
  by_contra! h
  let diff z := e.atHeight z - f.atHeight z
  have hc : Continuous diff := e.continuous_atHeight.sub f.continuous_atHeight
  have hl : 0 < diff l := sub_pos.mpr h
  have hr : diff x < 0 := sub_neg.mpr horder
  obtain ⟨z, hz, he⟩ :=
    intermediate_value_Icc' hlx.le hc.continuousOn ⟨hr.le, hl.le⟩
  have hzl : l < z := hz.1.lt_of_ne (by
    intro heq
    subst z
    exact hl.ne' he)
  exact hsep z ⟨hzl, hz.2⟩ (sub_eq_zero.mp he)

/-- Let `e` and `f` leave the same vertex and let `g` be strictly between them at an abscissa `x` at
which all three edges are active. Suppose `g` stays disjoint from `e` and from `f` over their common
open spans (`hne_left`, `hne_right`), the start of `e` lies on `g` only if it is the start of `g`
(`hstart`), and when `g` starts to the right of the common start its start lies on neither `e` nor
`f` (`hboundary_left`, `hboundary_right`). Then either `g` leaves the same vertex with a slope
strictly between those of `e` and `f`, or it starts strictly to the right of that vertex and
strictly inside the gap between `e` and `f` at its own starting abscissa. -/
theorem intervening_edge_start {e f g : SweepEdge} {x : ℝ}
    (hs : e.start = f.start)
    (he : x ∈ Ioo e.start.1 e.finish.1) (hf : x ∈ Ioo f.start.1 f.finish.1)
    (hg : x ∈ Ioo g.start.1 g.finish.1)
    (hleft : e.atHeight x < g.atHeight x)
    (hright : g.atHeight x < f.atHeight x)
    (hne_left : ∀ z ∈ Ioo (max e.start.1 g.start.1) (min e.finish.1 g.finish.1),
      e.atHeight z ≠ g.atHeight z)
    (hne_right : ∀ z ∈ Ioo (max f.start.1 g.start.1) (min f.finish.1 g.finish.1),
      g.atHeight z ≠ f.atHeight z)
    (hstart : e.start ∈ segment ℝ g.start g.finish → e.start = g.start)
    (hboundary_left : e.start.1 < g.start.1 →
      g.start ∉ segment ℝ e.start e.finish)
    (hboundary_right : f.start.1 < g.start.1 →
      g.start ∉ segment ℝ f.start f.finish) :
    (g.start = e.start ∧ e.slope < g.slope ∧ g.slope < f.slope) ∨
      (e.start.1 < g.start.1 ∧ e.atHeight g.start.1 < g.start.2 ∧
        g.start.2 < f.atHeight g.start.1) := by
  let l := max e.start.1 g.start.1
  have hlx : l < x := max_lt he.1 hg.1
  have hle : e.atHeight l ≤ g.atHeight l := height_le_at_left hlx
    (fun z hz => hne_left z ⟨hz.1, lt_min (hz.2.trans_lt he.2) (hz.2.trans_lt hg.2)⟩)
    hleft
  have hge : g.atHeight l ≤ f.atHeight l := height_le_at_left hlx
    (fun z hz => hne_right z
      ⟨by simpa only [← hs] using hz.1, lt_min (hz.2.trans_lt hf.2) (hz.2.trans_lt hg.2)⟩)
    hright
  by_cases h : e.start.1 < g.start.1
  · have hl : l = g.start.1 := max_eq_right h.le
    rw [hl, g.atHeight_start] at hle hge
    refine Or.inr ⟨h, hle.lt_of_ne ?_, hge.lt_of_ne ?_⟩
    · intro heq
      apply hboundary_left h
      have hm := e.atHeight_mem_segment ⟨h.le, hg.1.le.trans he.2.le⟩
      rwa [heq] at hm
    · intro heq
      have h' : f.start.1 < g.start.1 := by rwa [← hs]
      apply hboundary_right h'
      have hm := f.atHeight_mem_segment ⟨h'.le, hg.1.le.trans hf.2.le⟩
      rwa [← heq] at hm
  · have h' := le_of_not_gt h
    have hl : l = e.start.1 := max_eq_left h'
    rw [hl] at hle hge
    rw [e.atHeight_start] at hle
    have hge' : g.atHeight e.start.1 ≤ e.start.2 := by
      simpa only [hs, f.atHeight_start] using hge
    have heq : g.atHeight e.start.1 = e.start.2 := hge'.antisymm hle
    have hsame : g.start = e.start := by
      symm
      apply hstart
      have hm := g.atHeight_mem_segment ⟨h', he.1.le.trans hg.2.le⟩
      rwa [heq] at hm
    refine Or.inl ⟨hsame, ?_, ?_⟩
    · rw [e.atHeight_eq, g.atHeight_eq, hsame, add_lt_add_iff_left] at hleft
      exact (mul_lt_mul_iff_right₀ (sub_pos.mpr he.1)).mp hleft
    · rw [g.atHeight_eq, f.atHeight_eq, hsame, ← hs, add_lt_add_iff_left] at hright
      exact (mul_lt_mul_iff_right₀ (sub_pos.mpr he.1)).mp hright

end PlanarSweep


end

end

section

noncomputable section

open Set
open scoped Topology

namespace PlanarSweep

/-- Let `h` be injective on the set `active` of labels (so equal heights give equal labels, not just
equal heights). Two open gaps `(h e, h f)` and `(h g, h k)` between consecutive active heights that
overlap have the same lower label and the same upper label: `(e, f) = (g, k)`. -/
theorem eq_of_overlapping_gaps {A : Type*} {active : Set A} {h : A → ℝ}
    (hinj : Set.InjOn h active)
    {e f g k : A} (he : e ∈ active) (hf : f ∈ active)
    (hg : g ∈ active) (hk : k ∈ active)
    (_hef : h e < h f) (_hgk : h g < h k)
    (hn₁ : ∀ a ∈ active, ¬ (h e < h a ∧ h a < h f))
    (hn₂ : ∀ a ∈ active, ¬ (h g < h a ∧ h a < h k))
    (heK : h e < h k) (hgF : h g < h f) :
    (e, f) = (g, k) := by
  apply Prod.ext
  · apply hinj he hg
    rcases lt_trichotomy (h e) (h g) with hlt | heq | hgt
    · exact (hn₁ g hg ⟨hlt, hgF⟩).elim
    · exact heq
    · exact (hn₂ e he ⟨hgt, heK⟩).elim
  · apply hinj hf hk
    rcases lt_trichotomy (h f) (h k) with hlt | heq | hgt
    · exact (hn₂ f hf ⟨hgF, hlt⟩).elim
    · exact heq
    · exact (hn₁ k hk ⟨heK, hgt⟩).elim

/-- A gap's two boundaries, together with its terminal point. The terminal point lies to the right
of the starts of both boundaries and at or before both of their finishes; the boundaries are
strictly separated at its abscissa and the point lies between them (inclusively). -/
structure ChargedGap where
  lower : SweepEdge
  upper : SweepEdge
  terminal : ℝ × ℝ
  lowerStarted : lower.start.1 < terminal.1
  upperStarted : upper.start.1 < terminal.1
  lowerActive : terminal.1 ≤ lower.finish.1
  upperActive : terminal.1 ≤ upper.finish.1
  sepAtTerminal : lower.atHeight terminal.1 < upper.atHeight terminal.1
  lowerBound : lower.atHeight terminal.1 ≤ terminal.2
  upperBound : terminal.2 ≤ upper.atHeight terminal.1

def ChargedGap.upperSlot (gap : ChargedGap) : Prop :=
  gap.terminal.2 < gap.upper.atHeight gap.terminal.1

/-- If two gaps have the same terminal point and are charged to the same side, there is a common
slice `x` before that terminal point, after the starts of all four boundaries, at which the two gaps
overlap: each gap is nonempty there, and each lower boundary is below the other gap's upper
boundary. -/
theorem ChargedGap.exists_overlap {a b : ChargedGap} (hpoint : a.terminal = b.terminal)
    (hslot : a.upperSlot ↔ b.upperSlot) :
    ∃ x < a.terminal.1,
      max a.lower.start.1 a.upper.start.1 < x ∧ max b.lower.start.1 b.upper.start.1 < x ∧
      a.lower.atHeight x < a.upper.atHeight x ∧ b.lower.atHeight x < b.upper.atHeight x ∧
      a.lower.atHeight x < b.upper.atHeight x ∧ b.lower.atHeight x < a.upper.atHeight x := by
  have ha := a.sepAtTerminal
  have hb : b.lower.atHeight a.terminal.1 < b.upper.atHeight a.terminal.1 := by
    rw [hpoint]
    exact b.sepAtTerminal
  have hcross : a.lower.atHeight a.terminal.1 < b.upper.atHeight a.terminal.1 ∧
      b.lower.atHeight a.terminal.1 < a.upper.atHeight a.terminal.1 := by
    by_cases h : a.upperSlot
    · have h' := hslot.mp h
      unfold ChargedGap.upperSlot at h h'
      rw [← hpoint] at h'
      have hbl := b.lowerBound
      rw [← hpoint] at hbl
      exact ⟨a.lowerBound.trans_lt h', hbl.trans_lt h⟩
    · have h' := mt hslot.mpr h
      unfold ChargedGap.upperSlot at h h'
      have ha' := a.upperBound.antisymm (le_of_not_gt h)
      have hb' := b.upperBound.antisymm (le_of_not_gt h')
      rw [← hpoint] at hb'
      exact ⟨ha.trans_le (ha'.symm.trans hb').le, hb.trans_le (hb'.symm.trans ha').le⟩
  have near (e f : SweepEdge) (he : e.atHeight a.terminal.1 < f.atHeight a.terminal.1) :
      ∀ᶠ x in 𝓝 a.terminal.1, e.atHeight x < f.atHeight x :=
    e.continuous_atHeight.continuousAt.eventually_lt f.continuous_atHeight.continuousAt he
  have hall := (near a.lower a.upper ha).and
    ((near b.lower b.upper hb).and
      ((near a.lower b.upper hcross.1).and (near b.lower a.upper hcross.2)))
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := hall.exists_Ioo_subset
  have hstarts : max (max a.lower.start.1 a.upper.start.1)
      (max b.lower.start.1 b.upper.start.1) < a.terminal.1 := by
    apply max_lt (max_lt a.lowerStarted a.upperStarted)
    rw [hpoint]
    exact max_lt b.lowerStarted b.upperStarted
  obtain ⟨x, hx, hxa⟩ := exists_between (max_lt hl hstarts)
  have hnear := hsub ⟨(le_max_left _ _).trans_lt hx, hxa.trans hr⟩
  exact ⟨x, hxa, (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hx),
    (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hx), hnear⟩

end PlanarSweep


end

end

section

noncomputable section

open Set

namespace PlanarSweep

/-- A finite straight-line drawing with distinct vertex abscissae. A segment contains no vertex
other than its own two endpoints (`vertexOnEdge`), and two distinct segments meet only at a
vertex (`vertexAtIntersection`); in particular they meet at a common endpoint or not at all. -/
structure SweepDrawing where
  vertices : Finset (ℝ × ℝ)
  edges : Finset SweepEdge
  distinctAbscissae : Set.InjOn Prod.fst (↑vertices : Set (ℝ × ℝ))
  endpoints : ∀ e ∈ edges, e.start ∈ vertices ∧ e.finish ∈ vertices
  vertexOnEdge : ∀ e ∈ edges, ∀ v ∈ vertices,
    v ∈ segment ℝ e.start e.finish → v = e.start ∨ v = e.finish
  vertexAtIntersection : ∀ e ∈ edges, ∀ f ∈ edges, e ≠ f →
    ∀ q ∈ segment ℝ e.start e.finish, q ∈ segment ℝ f.start f.finish → q ∈ vertices

namespace SweepDrawing

def activeEdges (D : SweepDrawing) (x : ℝ) : Set SweepEdge :=
  {e | e ∈ D.edges ∧ x ∈ Ioo e.start.1 e.finish.1}

theorem height_injective (D : SweepDrawing) (x : ℝ) :
    Set.InjOn (fun e => SweepEdge.atHeight e x) (D.activeEdges x) := by
  intro e he f hf hheight
  by_contra hne
  have he' := e.atHeight_mem_segment ⟨he.2.1.le, he.2.2.le⟩
  have hf' := f.atHeight_mem_segment ⟨hf.2.1.le, hf.2.2.le⟩
  have hh : e.atHeight x = f.atHeight x := hheight
  rw [← hh] at hf'
  have hv := D.vertexAtIntersection e he.1 f hf.1 hne _ he' hf'
  rcases D.vertexOnEdge e he.1 _ hv he' with heq | heq
  · exact he.2.1.ne (congrArg Prod.fst heq).symm
  · exact he.2.2.ne (congrArg Prod.fst heq)

/-- The boundaries of a gap leave the same vertex with consecutive slopes. -/
structure OutgoingGap (D : SweepDrawing) where
  lower : SweepEdge
  upper : SweepEdge
  lowerMem : lower ∈ D.edges
  upperMem : upper ∈ D.edges
  sameStart : lower.start = upper.start
  slopeLt : lower.slope < upper.slope
  noBetween : ∀ e ∈ D.edges, e.start = lower.start →
    ¬ (lower.slope < e.slope ∧ e.slope < upper.slope)

namespace OutgoingGap

variable {D : SweepDrawing}

theorem height_lt (gap : D.OutgoingGap) {x : ℝ} (hx : gap.lower.start.1 < x) :
    gap.lower.atHeight x < gap.upper.atHeight x := by
  rw [SweepEdge.atHeight_eq, SweepEdge.atHeight_eq, ← gap.sameStart]
  have := mul_lt_mul_of_pos_left gap.slopeLt (sub_pos.mpr hx)
  linarith

def TerminalCandidate (gap : D.OutgoingGap) (v : ℝ × ℝ) : Prop :=
  gap.lower.start.1 < v.1 ∧ v.1 ≤ min gap.lower.finish.1 gap.upper.finish.1 ∧
  gap.lower.atHeight v.1 ≤ v.2 ∧ v.2 ≤ gap.upper.atHeight v.1

theorem exists_candidate (gap : D.OutgoingGap) :
    ∃ v ∈ D.vertices, gap.TerminalCandidate v := by
  rcases le_total gap.lower.finish.1 gap.upper.finish.1 with h | h
  · have hlt := gap.height_lt gap.lower.forward
    rw [gap.lower.atHeight_finish] at hlt
    exact ⟨gap.lower.finish, (D.endpoints _ gap.lowerMem).2, gap.lower.forward,
      le_min le_rfl h, gap.lower.atHeight_finish.le, hlt.le⟩
  · have hforward : gap.lower.start.1 < gap.upper.finish.1 := by
      rw [gap.sameStart]
      exact gap.upper.forward
    have hlt := gap.height_lt hforward
    rw [gap.upper.atHeight_finish] at hlt
    exact ⟨gap.upper.finish, (D.endpoints _ gap.upperMem).2, hforward,
      le_min h le_rfl, hlt.le, gap.upper.atHeight_finish.symm.le⟩

/-- A gap has a leftmost terminal candidate: among the vertices strictly to the right of the common
start of its two boundaries, whose abscissa is at most the earlier finish abscissa of the two, and
that lie between the boundaries (inclusively) at their own abscissa, one has the least abscissa.
The common start is excluded. -/
theorem exists_first_terminal (gap : D.OutgoingGap) :
    ∃ v ∈ D.vertices, gap.TerminalCandidate v ∧
      ∀ w ∈ D.vertices, gap.TerminalCandidate w → v.1 ≤ w.1 := by
  classical
  let candidates := D.vertices.filter gap.TerminalCandidate
  have hnonempty : candidates.Nonempty := by
    obtain ⟨v, hv, hc⟩ := gap.exists_candidate
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hc⟩⟩
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image candidates Prod.fst hnonempty
  have hv' := Finset.mem_filter.mp hv
  exact ⟨v, hv'.1, hv'.2, fun w hw hc => hmin w (Finset.mem_filter.mpr ⟨hw, hc⟩)⟩

def firstTerminal (gap : D.OutgoingGap) : ℝ × ℝ :=
  gap.exists_first_terminal.choose

theorem firstTerminal_spec (gap : D.OutgoingGap) :
    gap.firstTerminal ∈ D.vertices ∧ gap.TerminalCandidate gap.firstTerminal ∧
      ∀ w ∈ D.vertices, gap.TerminalCandidate w → gap.firstTerminal.1 ≤ w.1 :=
  gap.exists_first_terminal.choose_spec

def charge (gap : D.OutgoingGap) : ChargedGap :=
  let hc := gap.firstTerminal_spec.2.1
  { lower := gap.lower
    upper := gap.upper
    terminal := gap.firstTerminal
    lowerStarted := hc.1
    upperStarted := by rw [← gap.sameStart]; exact hc.1
    lowerActive := (le_min_iff.mp hc.2.1).1
    upperActive := (le_min_iff.mp hc.2.1).2
    sepAtTerminal := gap.height_lt hc.1
    lowerBound := hc.2.2.1
    upperBound := hc.2.2.2 }

theorem empty_before_charge (gap : D.OutgoingGap) {x : ℝ}
    (hstart : gap.lower.start.1 < x) (hterm : x < gap.firstTerminal.1)
    {e : SweepEdge} (he : e ∈ D.activeEdges x) :
    ¬ (gap.lower.atHeight x < e.atHeight x ∧ e.atHeight x < gap.upper.atHeight x) := by
  rintro ⟨hl, hr⟩
  have hc := gap.firstTerminal_spec
  have hlx : gap.lower ∈ D.activeEdges x :=
    ⟨gap.lowerMem, hstart, hterm.trans_le gap.charge.lowerActive⟩
  have hrStart : gap.upper.start.1 < x := by rwa [← gap.sameStart]
  have hrx : gap.upper ∈ D.activeEdges x :=
    ⟨gap.upperMem, hrStart, hterm.trans_le gap.charge.upperActive⟩
  have sep {a b : SweepEdge} (ha : a ∈ D.edges) (hb : b ∈ D.edges) (hne : a ≠ b)
      (z : ℝ) (hz : z ∈ Ioo (max a.start.1 b.start.1) (min a.finish.1 b.finish.1)) :
      a.atHeight z ≠ b.atHeight z := by
    intro heq
    exact hne (D.height_injective z
      ⟨ha, (le_max_left _ _).trans_lt hz.1, hz.2.trans_le (min_le_left _ _)⟩
      ⟨hb, (le_max_right _ _).trans_lt hz.1, hz.2.trans_le (min_le_right _ _)⟩ heq)
  have heStart := (D.endpoints e he.1).1
  have hleftStart : gap.lower.start ∈ segment ℝ e.start e.finish → gap.lower.start = e.start := by
    intro hm
    rcases D.vertexOnEdge e he.1 _ (D.endpoints _ gap.lowerMem).1 hm with heq | heq
    · exact heq
    · exact ((hstart.trans he.2.2).ne (congrArg Prod.fst heq)).elim
  have boundary {a : SweepEdge} (ha : a ∈ D.activeEdges x) (hlt : a.start.1 < e.start.1) :
      e.start ∉ segment ℝ a.start a.finish := by
    intro hm
    rcases D.vertexOnEdge a ha.1 _ heStart hm with h | h
    · exact hlt.ne (congrArg Prod.fst h).symm
    · exact (he.2.1.trans ha.2.2).ne (congrArg Prod.fst h)
  rcases intervening_edge_start gap.sameStart hlx.2 hrx.2 he.2 hl hr
      (sep gap.lowerMem he.1 (fun h => hl.ne (congrArg (fun a => SweepEdge.atHeight a x) h)))
      (fun z hz => sep he.1 gap.upperMem
        (fun h => hr.ne (congrArg (fun a => SweepEdge.atHeight a x) h)) z (by
          simpa only [max_comm, min_comm] using hz))
      hleftStart (boundary hlx) (boundary hrx) with hsame | hlater
  · exact gap.noBetween e he.1 hsame.1 hsame.2
  · have hlt : e.start.1 < gap.firstTerminal.1 := he.2.1.trans hterm
    have hcand : gap.TerminalCandidate e.start :=
      ⟨hlater.1, hlt.le.trans hc.2.1.2.1, hlater.2.1.le, hlater.2.2.le⟩
    exact hlt.not_ge (hc.2.2 _ heStart hcand)

theorem eq_of_same_charge {a b : D.OutgoingGap} (hpoint : a.firstTerminal = b.firstTerminal)
    (hslot : a.charge.upperSlot ↔ b.charge.upperSlot) : a = b := by
  obtain ⟨x, hxt, ha, hb, haLt, hbLt, hl, hr⟩ := ChargedGap.exists_overlap
    (a := a.charge) (b := b.charge) hpoint hslot
  change x < a.firstTerminal.1 at hxt
  have hxt' : x < b.firstTerminal.1 := by rwa [← hpoint]
  have avail (g : D.OutgoingGap) (hg : max g.lower.start.1 g.upper.start.1 < x)
      (ht : x < g.firstTerminal.1) :
      g.lower ∈ D.activeEdges x ∧ g.upper ∈ D.activeEdges x :=
    ⟨⟨g.lowerMem, (le_max_left _ _).trans_lt hg, ht.trans_le g.charge.lowerActive⟩,
      ⟨g.upperMem, (le_max_right _ _).trans_lt hg, ht.trans_le g.charge.upperActive⟩⟩
  obtain ⟨ha₁, ha₂⟩ := avail a ha hxt
  obtain ⟨hb₁, hb₂⟩ := avail b hb hxt'
  have heq := eq_of_overlapping_gaps (D.height_injective x) ha₁ ha₂ hb₁ hb₂ haLt hbLt
    (fun _ he => a.empty_before_charge ha₁.2.1 hxt he)
    (fun _ he => b.empty_before_charge hb₁.2.1 hxt' he) hl hr
  cases a
  cases b
  cases heq
  rfl

end OutgoingGap
theorem eq_of_start_and_slope (D : SweepDrawing) {e f : SweepEdge}
    (he : e ∈ D.edges) (hf : f ∈ D.edges) (hstart : e.start = f.start)
    (hslope : e.slope = f.slope) : e = f := by
  have hforward : e.start.1 < f.finish.1 := by rw [hstart]; exact f.forward
  obtain ⟨x, hxl, hxr⟩ := exists_between (lt_min e.forward hforward)
  apply D.height_injective x
  · exact ⟨he, hxl, hxr.trans_le (min_le_left _ _)⟩
  · exact ⟨hf, by simpa only [← hstart] using hxl, hxr.trans_le (min_le_right _ _)⟩
  · change e.atHeight x = f.atHeight x
    rw [e.atHeight_eq, f.atHeight_eq, hstart, hslope]

private def IsFirst (D : SweepDrawing) (e : SweepEdge) : Prop :=
  ∀ f ∈ D.edges, f.start = e.start → e.slope ≤ f.slope

private theorem first_or_gap (D : SweepDrawing) (e : SweepEdge) (he : e ∈ D.edges) :
    D.IsFirst e ∨ ∃ gap : D.OutgoingGap, gap.upper = e := by
  classical
  by_cases hfirst : D.IsFirst e
  · exact Or.inl hfirst
  · let smaller := D.edges.filter (fun f => f.start = e.start ∧ f.slope < e.slope)
    have hnonempty : smaller.Nonempty := by
      unfold IsFirst at hfirst
      push Not at hfirst
      obtain ⟨f, hf, hstart, hslope⟩ := hfirst
      exact ⟨f, Finset.mem_filter.mpr ⟨hf, hstart, hslope⟩⟩
    obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image smaller SweepEdge.slope hnonempty
    obtain ⟨hf', hstart, hslope⟩ := Finset.mem_filter.mp hf
    refine Or.inr ⟨⟨f, e, hf', he, hstart, hslope, ?_⟩, rfl⟩
    rintro g hg hstart' ⟨hfg, hge⟩
    exact hfg.not_ge (hmax g (Finset.mem_filter.mpr ⟨hg, hstart'.trans hstart, hge⟩))

/-- A total edge count: a sweep drawing has at most three times as many edges as vertices (not a
bound on the degree of any one vertex). Each edge is labelled by the vertex it starts at, if it is
the first outgoing edge there, and otherwise by the terminal vertex and one of the two sides of
the gap that it bounds from above; distinct edges get distinct labels in `V ⊕ (V × Bool)`. -/
theorem card_edges_le_three_mul (D : SweepDrawing) : D.edges.card ≤ 3 * D.vertices.card := by
  classical
  let V := ↥D.vertices
  let gapLabel (gap : D.OutgoingGap) : V × Bool :=
    (⟨gap.firstTerminal, gap.firstTerminal_spec.1⟩, decide gap.charge.upperSlot)
  let admissible (e : ↥D.edges) (label : V ⊕ (V × Bool)) :=
    match label with
    | .inl v => e.val.start = v.val ∧ D.IsFirst e.val
    | .inr p => ∃ gap : D.OutgoingGap, gap.upper = e.val ∧ gapLabel gap = p
  have hlabel (e : ↥D.edges) : ∃ label, admissible e label := by
    rcases D.first_or_gap e e.property with hfirst | ⟨gap, he⟩
    · exact ⟨.inl ⟨e.val.start, (D.endpoints e e.property).1⟩, rfl, hfirst⟩
    · exact ⟨.inr (gapLabel gap), gap, he, rfl⟩
  choose label hlabel using hlabel
  have hinj : Function.Injective label := by
    intro e f hef
    have he := hlabel e
    have hf := hlabel f
    rw [← hef] at hf
    cases h : label e with
    | inl v =>
      rw [h] at he hf
      obtain ⟨he₁, he₂⟩ := he
      obtain ⟨hf₁, hf₂⟩ := hf
      have hstart := he₁.trans hf₁.symm
      exact Subtype.ext (D.eq_of_start_and_slope e.property f.property hstart
        (le_antisymm (he₂ f f.property hstart.symm) (hf₂ e e.property hstart)))
    | inr p =>
      rw [h] at he hf
      obtain ⟨a, ha, haLabel⟩ := he
      obtain ⟨b, hb, hbLabel⟩ := hf
      have heq := haLabel.trans hbLabel.symm
      have hp : a.firstTerminal = b.firstTerminal :=
        congrArg (fun q : V × Bool => q.1.val) heq
      have hdec : decide a.charge.upperSlot = decide b.charge.upperSlot := congrArg Prod.snd heq
      have hslot : a.charge.upperSlot ↔ b.charge.upperSlot := by
        exact decide_eq_decide.mp hdec
      exact Subtype.ext (ha.symm.trans
        (congrArg OutgoingGap.upper (OutgoingGap.eq_of_same_charge hp hslot) |>.trans hb))
  have h := Fintype.card_le_of_injective label hinj
  have h2 : Fintype.card (V ⊕ (V × Bool)) = 3 * D.vertices.card := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, V, Fintype.card_coe]
    omega
  rw [Fintype.card_coe, h2] at h
  exact h

end SweepDrawing
end PlanarSweep


end

end

end MathlibExt.Geometry.SzemerediTrotter
