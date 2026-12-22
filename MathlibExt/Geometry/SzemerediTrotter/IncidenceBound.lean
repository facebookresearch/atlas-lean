/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SzemerediTrotter.Drawing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib

/-!
# Crossing bounds for point-line incidence drawings

The incidence graph of a finite set of points and lines in the plane is drawn with straight
segments, and the drawing is shown to have at most `|L| ^ 2` crossings. Combining this with the
cubic crossing lower bound that follows from the sparse edge bound for crossing-free edge
subsets (proved by a left-to-right sweep) gives the Szemerédi–Trotter incidence bound
`IncidenceAlgebra.szemerediTrotter_plane`.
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

/-- A horizontal shear can separate all vertex abscissae simultaneously. -/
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

/-- The height of the line through two points at abscissa `x`. -/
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

/-- Two disjoint segment interiors retain their vertical order over their common span. -/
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

/-- An edge strictly between an outgoing pair either leaves the same vertex with
an intermediate slope, or it starts later and strictly inside the gap. -/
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

/-- Two open gaps between consecutive heights cannot overlap unless their
lower and upper boundaries agree. -/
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

/-- A gap's two boundaries, together with the abscissa at which the gap ends. -/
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

/-- Two gaps charged to the same point and side overlap immediately before
their common terminal vertex. -/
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

/-- A finite straight-line drawing after separating all vertex abscissae. -/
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

/-- Charge the gap at the leftmost vertex in its closed wedge, up to and
including the earlier endpoint of its boundaries. -/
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
  · show e.atHeight x = f.atHeight x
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

/-- There are at most three edges per vertex. One slot is used by the first
outgoing edge and two by the terminal sides of gaps between outgoing edges. -/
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
      exact Subtype.ext (ha.symm.trans (congrArg OutgoingGap.upper (OutgoingGap.eq_of_same_charge hp hslot) |>.trans hb))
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

section

noncomputable section

open Finset
open scoped BigOperators

namespace CrossingSampling

variable {V A E X : Type*} [DecidableEq V]

private def weight (p : ℝ) (s t : Finset V) : ℝ :=
  p ^ t.card * (1 - p) ^ (s \ t).card

private theorem sum_weight_containing (p : ℝ) {s r : Finset V} (hr : r ⊆ s) :
    (∑ t ∈ s.powerset, if r ⊆ t then weight p s t else 0) = p ^ r.card := by
  classical
  let g (v : V) := if v ∈ r then (0 : ℝ) else 1 - p
  have hprod : (∏ v ∈ s, (p + g v)) = p ^ r.card := by
    calc
      _ = (∏ v ∈ r, (p + g v)) * ∏ v ∈ s \ r, (p + g v) := by
        have hdisj : Disjoint (s \ r) r := by
          exact Finset.disjoint_left.mpr fun _ hv hr' => (Finset.mem_sdiff.mp hv).2 hr'
        rw [mul_comm, ← Finset.prod_union hdisj, sdiff_union_of_subset hr]
      _ = _ := by
        have h₁ : (∏ v ∈ r, (p + g v)) = p ^ r.card :=
          Finset.prod_eq_pow_card fun v hv => by simp [g, hv]
        have h₂ : (∏ v ∈ s \ r, (p + g v)) = 1 :=
          Finset.prod_eq_one fun v hv => by simp [g, (Finset.mem_sdiff.mp hv).2]
        rw [h₁, h₂, mul_one]
  rw [← hprod, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Finset.prod_const]
  by_cases h : r ⊆ t
  · rw [if_pos h]
    unfold weight
    congr 1
    symm
    exact Finset.prod_eq_pow_card fun v hv => by
      have hv' := (Finset.mem_sdiff.mp hv).2
      exact if_neg (show v ∉ r from fun hvr => hv' (h hvr))
  · rw [if_neg h]
    simp only [Finset.subset_iff, not_forall] at h
    obtain ⟨v, hvr, hvt⟩ := h
    have hv : v ∈ s \ t := Finset.mem_sdiff.mpr ⟨hr hvr, hvt⟩
    rw [Finset.prod_eq_zero hv (by simp [g, hvr]), mul_zero]

private theorem sum_weight_count (p : ℝ) (s : Finset V) (a : Finset A)
    (support : A → Finset V) (k : ℕ)
    (hs : ∀ i ∈ a, support i ⊆ s) (hk : ∀ i ∈ a, (support i).card = k) :
    (∑ t ∈ s.powerset, weight p s t * ((a.filter fun i => support i ⊆ t).card : ℝ)) =
      (a.card : ℝ) * p ^ k := by
  classical
  calc
    _ = ∑ t ∈ s.powerset, ∑ i ∈ a, if support i ⊆ t then weight p s t else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ i ∈ a, ∑ t ∈ s.powerset, if support i ⊆ t then weight p s t else 0 :=
      Finset.sum_comm
    _ = _ := by
      trans ∑ _i ∈ a, p ^ k
      · exact Finset.sum_congr rfl fun i hi => by rw [sum_weight_containing p (hs i hi), hk i hi]
      · rw [Finset.sum_const, nsmul_eq_mul]

/-- Every sample obeys the planar deletion bound. If each crossing survives only when
four distinct vertices survive, averaging the bound yields the cubic crossing estimate. -/
theorem cubic_bound (s : Finset V) (edges : Finset E) (crossings : Finset X)
    (ends : E → Finset V) (corners : X → Finset V)
    (he : ∀ e ∈ edges, ends e ⊆ s ∧ (ends e).card = 2)
    (hx : ∀ x ∈ crossings, corners x ⊆ s ∧ (corners x).card = 4)
    (hdense : 4 * s.card ≤ edges.card)
    (hdelete : ∀ t ⊆ s,
      (edges.filter fun e => ends e ⊆ t).card ≤
        3 * t.card + (crossings.filter fun x => corners x ⊆ t).card) :
    (edges.card : ℝ) ^ 3 / (64 * (s.card : ℝ) ^ 2) ≤ (crossings.card : ℝ) := by
  classical
  by_cases hs : s.card = 0
  · simp [hs]
  have hn : (0 : ℝ) < s.card := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hm : (0 : ℝ) < edges.card := by
    exact_mod_cast (show 0 < edges.card by omega)
  let p : ℝ := 4 * (s.card : ℝ) / edges.card
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp₁ : p ≤ 1 := by
    apply (div_le_one hm).mpr
    exact_mod_cast hdense
  have hv : ∀ v ∈ s, ({v} : Finset V) ⊆ s := fun _ hv => Finset.singleton_subset_iff.mpr hv
  have hsumVertex :
      (∑ t ∈ s.powerset, weight p s t * (t.card : ℝ)) = (s.card : ℝ) * p := by
    have hfilter (t : Finset V) (ht : t ∈ s.powerset) :
        (s.filter fun v => ({v} : Finset V) ⊆ t) = t := by
      ext v
      simp only [Finset.mem_filter, Finset.singleton_subset_iff]
      exact ⟨And.right, fun h => ⟨Finset.mem_powerset.mp ht h, h⟩⟩
    have h := sum_weight_count p s s (fun v => {v}) 1 hv (fun _ _ => Finset.card_singleton _)
    rw [pow_one] at h
    rw [← h]
    exact Finset.sum_congr rfl fun t ht => by rw [hfilter t ht]
  have hsum := Finset.sum_le_sum (s := s.powerset) (fun t ht =>
    mul_le_mul_of_nonneg_left
      (show ((edges.filter fun e => ends e ⊆ t).card : ℝ) ≤
          3 * (t.card : ℝ) + (crossings.filter fun x => corners x ⊆ t).card by
        exact_mod_cast hdelete t (Finset.mem_powerset.mp ht))
      (show 0 ≤ weight p s t from mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp₁) _)))
  simp only [mul_add, Finset.sum_add_distrib, show ∀ a b : ℝ, a * (3 * b) = 3 * (a * b) by
    intro a b; ring, ← Finset.mul_sum] at hsum
  rw [sum_weight_count p s edges ends 2 (fun e he' => (he e he').1) (fun e he' => (he e he').2),
    sum_weight_count p s crossings corners 4 (fun x hx' => (hx x hx').1) (fun x hx' => (hx x hx').2),
    hsumVertex] at hsum
  have hpPos : 0 < p := by dsimp [p]; positivity
  have hpm : p * (edges.card : ℝ) = 4 * (s.card : ℝ) := by
    exact div_mul_cancel₀ _ hm.ne'
  have hedge : (edges.card : ℝ) * p ^ 2 = 4 * ((s.card : ℝ) * p) := by
    calc
      _ = (p * (edges.card : ℝ)) * p := by ring
      _ = _ := by rw [hpm]; ring
  rw [hedge] at hsum
  have h₁ : (s.card : ℝ) * p ≤ (crossings.card : ℝ) * p ^ 4 := by linarith
  have h₂ : (s.card : ℝ) ≤ (crossings.card : ℝ) * p ^ 3 := by
    apply (mul_le_mul_iff_right₀ hpPos).mp
    calc
      p * (s.card : ℝ) = (s.card : ℝ) * p := mul_comm _ _
      _ ≤ (crossings.card : ℝ) * p ^ 4 := h₁
      _ = p * ((crossings.card : ℝ) * p ^ 3) := by ring
  have h₃ := mul_le_mul_of_nonneg_right h₂ (pow_nonneg hm.le 3)
  rw [mul_assoc, ← mul_pow, hpm] at h₃
  apply (div_le_iff₀ (by positivity)).mpr
  apply (mul_le_mul_iff_left₀ hn).mp
  convert h₃ using 1 <;> ring

end CrossingSampling


end

end

section

noncomputable section


namespace CrossingDeletion

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

abbrev Crossing (V : Type*) := (ℝ × ℝ) × V × V × V × V

def firstEdge (x : Crossing V) : Sym2 V := s(x.2.1, x.2.2.1)

def secondEdge (x : Crossing V) : Sym2 V := s(x.2.2.2.1, x.2.2.2.2)

private def corners (x : Crossing V) : Finset V :=
  (firstEdge x).toFinset ∪ (secondEdge x).toFinset
omit [DecidableRel G.Adj] in

/-- If two retained edges meet, the intersection is one of their common endpoints. -/
theorem common_endpoint_of_intersection (D : GraphDrawing G) {E : Finset (Sym2 V)}
    (hfree : ∀ x ∈ D.crossings, firstEdge x ∉ E ∨ secondEdge x ∉ E)
    {u v w z : V} (huv : G.Adj u v) (hwz : G.Adj w z)
    (huvE : s(u, v) ∈ E) (hwzE : s(w, z) ∈ E) (hne : s(u, v) ≠ s(w, z))
    {x : ℝ × ℝ} (h₁ : x ∈ Set.range (D.edgeArc huv).toFun)
    (h₂ : x ∈ Set.range (D.edgeArc hwz).toFun) :
    ∃ b ∈ s(u, v), b ∈ s(w, z) ∧ D.vertexMap b = x := by
  classical
  by_cases hx : x ∈ Set.range D.vertexMap
  · obtain ⟨b, rfl⟩ := hx
    have endpoint {a c : V} (h : G.Adj a c) (hb : D.vertexMap b ∈ Set.range (D.edgeArc h).toFun) :
        b ∈ s(a, c) := by
      by_contra hn
      simp only [Sym2.mem_iff, not_or] at hn
      exact D.no_vertex_on_edge a c b h hn.1 hn.2 hb
    exact ⟨b, endpoint huv h₁, endpoint hwz h₂, rfl⟩
  have orient {a b : V} (h : G.Adj a b) (he : s(a, b) ∈ E)
      (hx' : x ∈ Set.range (D.edgeArc h).toFun) :
      ∃ (c d : V) (hcd : G.Adj c d), s(c, d) = s(a, b) ∧ s(c, d) ∈ E ∧
        D.ind c < D.ind d ∧ x ∈ Set.range (D.edgeArc hcd).toFun := by
    rcases lt_or_gt_of_ne (fun h' => h.ne (D.ind_injective h')) with hlt | hlt
    · exact ⟨a, b, h, rfl, he, hlt, hx'⟩
    · exact ⟨b, a, G.adj_symm h, Sym2.eq_swap, Sym2.eq_swap ▸ he, hlt,
        D.no_double_edge a b h ▸ hx'⟩
  obtain ⟨a, b, hab, habEq, habE, habLt, habX⟩ := orient huv huvE h₁
  obtain ⟨c, d, hcd, hcdEq, hcdE, hcdLt, hcdX⟩ := orient hwz hwzE h₂
  have hne' : ({a, b} : Set V) ≠ {c, d} := by
    intro he
    apply hne
    rw [← habEq, ← hcdEq]
    apply SetLike.coe_injective
    simpa only [Sym2.coe_mk] using he
  have impossible {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
      (habE : s(a, b) ∈ E) (hcdE : s(c, d) ∈ E)
      (habLt : D.ind a < D.ind b) (hcdLt : D.ind c < D.ind d)
      (hOrder : D.ind a < D.ind c ∨ (D.ind a = D.ind c ∧ D.ind b < D.ind d))
      (hne : ({a, b} : Set V) ≠ {c, d})
      (habX : x ∈ Set.range (D.edgeArc hab).toFun) (hcdX : x ∈ Set.range (D.edgeArc hcd).toFun) :
      False := by
    have hcross := (D.crossings_spec x a b c d).mpr
      ⟨hab, hcd, habLt, hcdLt, hOrder, hne, habX, hcdX, hx⟩
    exact (hfree _ hcross).elim (fun h => h habE) (fun h => h hcdE)
  exfalso
  rcases lt_trichotomy (D.ind a) (D.ind c) with hac | hac | hca
  · exact impossible hab hcd habE hcdE habLt hcdLt (Or.inl hac) hne' habX hcdX
  · rcases lt_trichotomy (D.ind b) (D.ind d) with hbd | hbd | hdb
    · exact impossible hab hcd habE hcdE habLt hcdLt (Or.inr ⟨hac, hbd⟩) hne' habX hcdX
    · obtain rfl := D.ind_injective hac
      obtain rfl := D.ind_injective hbd
      exact hne' rfl
    · exact impossible hcd hab hcdE habE hcdLt habLt (Or.inr ⟨hac.symm, hdb⟩)
        hne'.symm hcdX habX
  · exact impossible hcd hab hcdE habE hcdLt habLt (Or.inl hca) hne'.symm hcdX habX

/-- Deleting the first edge at every surviving crossing leaves a crossing-free subdrawing. -/
theorem cubic_bound (D : GraphDrawing G)
    (hdisjoint : ∀ x ∈ D.crossings, Disjoint (firstEdge x).toFinset (secondEdge x).toFinset)
    (hplanar : ∀ (t : Finset V) (E : Finset (Sym2 V)),
      E ⊆ G.edgeFinset →
      (∀ e ∈ E, e.toFinset ⊆ t) →
      (∀ x ∈ D.crossings, firstEdge x ∉ E ∨ secondEdge x ∉ E) →
      E.card ≤ 3 * t.card)
    (hdense : 4 * Fintype.card V ≤ G.edgeFinset.card) :
    (G.edgeFinset.card : ℝ) ^ 3 / (64 * (Fintype.card V : ℝ) ^ 2) ≤ (D.numCrossings : ℝ) := by
  classical
  simpa only [Finset.card_univ, GraphDrawing.numCrossings] using
    (CrossingSampling.cubic_bound Finset.univ G.edgeFinset D.crossings Sym2.toFinset corners
      (fun e he => ⟨Finset.subset_univ _, Sym2.card_toFinset_of_not_isDiag _
        (G.not_isDiag_of_mem_edgeFinset he)⟩) (by
        rintro ⟨p, u, v, w, z⟩ hx
        obtain ⟨huv, hwz, _⟩ := (D.crossings_spec p u v w z).mp hx
        have h := hdisjoint (p, u, v, w, z) hx
        change Disjoint s(u, v).toFinset s(w, z).toFinset at h
        refine ⟨Finset.subset_univ _, ?_⟩
        change (s(u, v).toFinset ∪ s(w, z).toFinset).card = 4
        rw [Finset.card_union_of_disjoint h, Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq,
          Finset.card_pair huv.ne, Finset.card_pair hwz.ne]) (by simpa using hdense) (by
        intro t _
        let sampled := G.edgeFinset.filter fun e => e.toFinset ⊆ t
        let live := D.crossings.filter fun x => corners x ⊆ t
        let removed := live.image firstEdge
        let kept := sampled \ removed
        have hkept : kept ⊆ sampled := Finset.sdiff_subset
        have hfree (x : Crossing V) (hx : x ∈ D.crossings) :
            firstEdge x ∉ kept ∨ secondEdge x ∉ kept := by
          by_contra! h
          have hfirst := (Finset.mem_filter.mp (hkept h.1)).2
          have hsecond := (Finset.mem_filter.mp (hkept h.2)).2
          have hlive : x ∈ live := Finset.mem_filter.mpr ⟨hx, Finset.union_subset hfirst hsecond⟩
          exact (Finset.mem_sdiff.mp h.1).2 (Finset.mem_image_of_mem firstEdge hlive)
        have hsmall := hplanar t kept (hkept.trans (Finset.filter_subset _ _))
          (fun e he => (Finset.mem_filter.mp (hkept he)).2) hfree
        have hcards : sampled.card ≤ kept.card + removed.card := by
          have hsub : sampled ⊆ kept ∪ removed := by
            intro e he
            by_cases h : e ∈ removed
            · exact Finset.mem_union_right _ h
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, h⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        exact hcards.trans (Nat.add_le_add hsmall Finset.card_image_le)))

end CrossingDeletion


end

end

section

noncomputable section


namespace CrossingDeletion

/-- It suffices to normalize each drawing without increasing its crossing count,
and to bound the number of edges in each crossing-free subdrawing. -/
theorem crossingNumber_bound_of_normalization {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (normalize : ∀ D : GraphDrawing G, ∃ D' : GraphDrawing G,
      D'.numCrossings ≤ D.numCrossings ∧
        ∀ x ∈ D'.crossings, Disjoint (firstEdge x).toFinset (secondEdge x).toFinset)
    (planar : ∀ (D : GraphDrawing G) (t : Finset V) (E : Finset (Sym2 V)),
      E ⊆ G.edgeFinset → (∀ e ∈ E, e.toFinset ⊆ t) →
      (∀ x ∈ D.crossings, firstEdge x ∉ E ∨ secondEdge x ∉ E) →
      E.card ≤ 3 * t.card)
    (dense : 4 * Fintype.card V ≤ G.edgeFinset.card) :
    ENNReal.ofReal ((1 / 64 : ℝ) * (G.edgeFinset.card : ℝ) ^ 3 /
      (Fintype.card V : ℝ) ^ 2) ≤ (CrossingNumber G : ENNReal) := by
  rw [CrossingNumber, ENat.toENNReal_iInf]
  refine le_iInf fun D => ?_
  obtain ⟨D', hcount, hdisjoint⟩ := normalize D
  have bound := cubic_bound D' hdisjoint (planar D') dense
  have hform : (1 / 64 : ℝ) * (G.edgeFinset.card : ℝ) ^ 3 / (Fintype.card V : ℝ) ^ 2 =
      (G.edgeFinset.card : ℝ) ^ 3 / (64 * (Fintype.card V : ℝ) ^ 2) := by
    rw [← div_div]
    ring
  rw [hform]
  have hcast : ((D.numCrossings : ℕ∞) : ENNReal) = ENNReal.ofReal (D.numCrossings : ℝ) := by
    simp
  rw [hcast]
  exact ENNReal.ofReal_le_ofReal (bound.trans (by exact_mod_cast hcount))

end CrossingDeletion


end

end

section

namespace IncidenceAlgebra
universe u

/-- An ordered list of points contributes one edge per consecutive pair. -/
theorem consecutivePairs_length {Point : Type u} (points : List Point) :
    (points.zip (points.drop 1)).length = points.length - 1 := by
  rw [List.length_zip, List.length_drop]
  exact Nat.min_eq_right (Nat.sub_le _ _)

/-- The points on one line contribute at most one more incidence than edge. -/
theorem points_le_consecutivePairs_add_one {Point : Type u} (points : List Point) :
    points.length ≤ (points.zip (points.drop 1)).length + 1 := by
  rw [consecutivePairs_length]
  omega

/-- Consecutive pairs of distinct listed points do not repeat. -/
theorem consecutivePairs_nodup {Point : Type u} {points : List Point}
    (hpoints : points.Nodup) : (points.zip (points.drop 1)).Nodup := by
  induction points with
  | nil => simp
  | cons p tail ih =>
    obtain ⟨hp, htail⟩ := List.nodup_cons.mp hpoints
    cases tail with
    | nil => simp
    | cons q remaining =>
      change ((p, q) :: (q :: remaining).zip remaining).Nodup
      apply List.nodup_cons.mpr
      exact ⟨fun h => hp (List.of_mem_zip h).1, ih htail⟩

/-- Every consecutive pair has distinct endpoints in the original list. -/
theorem consecutivePairs_endpoints {Point : Type u} {points : List Point} {p q : Point}
    (hpoints : points.Nodup) (hpair : (p, q) ∈ points.zip (points.drop 1)) :
    p ∈ points ∧ q ∈ points ∧ p ≠ q := by
  induction points with
  | nil => simp at hpair
  | cons first tail ih =>
    obtain ⟨hfirst, htail⟩ := List.nodup_cons.mp hpoints
    cases tail with
    | nil => simp at hpair
    | cons second remaining =>
      change (p, q) ∈ (first, second) :: (second :: remaining).zip remaining at hpair
      rcases List.mem_cons.mp hpair with heq | hrest
      · cases heq
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
          fun h => hfirst (h ▸ List.mem_cons_self)⟩
      · obtain ⟨hp, hq, hpq⟩ := ih htail hrest
        exact ⟨List.mem_cons_of_mem _ hp, List.mem_cons_of_mem _ hq, hpq⟩

/-- Consecutive pairs inherit any strict order respected by the point list. -/
theorem consecutivePairs_ordered {Point : Type u} {rel : Point → Point → Prop}
    {points : List Point} {p q : Point} (hpoints : points.Pairwise rel)
    (hpair : (p, q) ∈ points.zip (points.drop 1)) : rel p q := by
  induction points with
  | nil => simp at hpair
  | cons first tail ih =>
    obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp hpoints
    cases tail with
    | nil => simp at hpair
    | cons second remaining =>
      change (p, q) ∈ (first, second) :: (second :: remaining).zip remaining at hpair
      rcases List.mem_cons.mp hpair with heq | hrest
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact hfirst _ List.mem_cons_self
      · exact ih htail hrest

/-- No listed point lies strictly between the endpoints of a consecutive pair. -/
theorem consecutivePairs_no_between {Point : Type u} {rel : Point → Point → Prop}
    (hasymm : ∀ {a b}, rel a b → ¬ rel b a)
    {points : List Point} {p q w : Point} (hpoints : points.Pairwise rel)
    (hpair : (p, q) ∈ points.zip (points.drop 1)) (hw : w ∈ points) :
    ¬ (rel p w ∧ rel w q) := by
  intro ⟨hpw, hwq⟩
  induction points with
  | nil => simp at hpair
  | cons first tail ih =>
    obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp hpoints
    cases tail with
    | nil => simp at hpair
    | cons second remaining =>
      change (p, q) ∈ (first, second) :: (second :: remaining).zip remaining at hpair
      rcases List.mem_cons.mp hpair with heq | hrest
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hasymm hpw hpw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hasymm hwq hwq
        exact hasymm ((List.pairwise_cons.mp htail).1 _ hw) hwq
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact hasymm hpw (hfirst _ (List.of_mem_zip hrest).1)
        exact ih htail hrest hw

/-- Count all incidences by listing the points on each line separately. -/
theorem incidences_le_consecutivePairs_add_lines {Point : Type u}
    (lines : List (List Point)) :
    lines.flatten.length ≤
      (lines.flatMap fun points => points.zip (points.drop 1)).length + lines.length := by
  induction lines with
  | nil => simp
  | cons points remaining ih =>
    simp only [List.flatten_cons, List.flatMap_cons, List.length_append, List.length_cons]
    have h := points_le_consecutivePairs_add_one points
    omega

/-- If distinct lines share at most one point, all their consecutive pairs are distinct. -/
theorem allConsecutivePairs_nodup {Point : Type u} {lines : List (List Point)}
    (hpoints : ∀ points ∈ lines, List.Nodup points)
    (hmeets : lines.Pairwise fun first second =>
      ∀ p q, p ∈ first → q ∈ first → p ∈ second → q ∈ second → p = q) :
    (lines.flatMap fun points => points.zip (points.drop 1)).Nodup := by
  induction lines with
  | nil => simp
  | cons first remaining ih =>
    obtain ⟨hfirstMeet, hremainingMeet⟩ := List.pairwise_cons.mp hmeets
    have hfirst := hpoints first List.mem_cons_self
    have hremaining : ∀ points ∈ remaining, List.Nodup points :=
      fun points h => hpoints points (List.mem_cons_of_mem _ h)
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨consecutivePairs_nodup hfirst, ih hremaining hremainingMeet, ?_⟩
    rintro ⟨p, q⟩ hpair _ hother rfl
    obtain ⟨second, hsecond, hsecondPair⟩ := List.mem_flatMap.mp hother
    obtain ⟨hp, hq, hpq⟩ := consecutivePairs_endpoints hfirst hpair
    obtain ⟨hp', hq', _⟩ := consecutivePairs_endpoints (hremaining second hsecond) hsecondPair
    exact hpq (hfirstMeet second hsecond p q hp hq hp' hq')

end IncidenceAlgebra


end

section

namespace IncidenceAlgebra

/-- Two lines that contain the same two distinct points coincide. -/
theorem line_eq_of_two_points {k V P : Type*} [DivisionRing k] [AddCommGroup V]
    [Module k V] [AddTorsor V P] {ℓ₁ ℓ₂ : AffineSubspace k P} {p q : P}
    (h₁ : ∃ a b : P, ℓ₁ = affineSpan k ({a, b} : Set P))
    (h₂ : ∃ a b : P, ℓ₂ = affineSpan k ({a, b} : Set P))
    (hp₁ : p ∈ ℓ₁) (hq₁ : q ∈ ℓ₁) (hp₂ : p ∈ ℓ₂) (hq₂ : q ∈ ℓ₂)
    (hpq : p ≠ q) : ℓ₁ = ℓ₂ := by
  obtain ⟨a, b, rfl⟩ := h₁
  obtain ⟨c, d, rfl⟩ := h₂
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp₁ hq₁ hpq).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne hp₂ hq₂ hpq)

/-- Turn the cubic edge estimate in the crossing-number argument into a real-power bound. -/
theorem edge_le_mul_rpow {e p l : ℝ} (he : 0 ≤ e) (hp : 0 ≤ p) (hl : 0 ≤ l)
    (h : e ^ (3 : ℕ) ≤ p ^ (2 : ℕ) * l ^ (2 : ℕ)) :
    e ≤ p ^ (2 / 3 : ℝ) * l ^ (2 / 3 : ℝ) := by
  have hcubed (x : ℝ) (hx : 0 ≤ x) :
      (x ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = x ^ (2 : ℕ) := by
    calc
      (x ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = x ^ ((2 / 3 : ℝ) * (3 : ℝ)) := by
        exact (Real.rpow_mul_natCast hx _ 3).symm
      _ = x ^ ((2 : ℕ) : ℝ) := by
        have hexponent : (2 / 3 : ℝ) * 3 = ((2 : ℕ) : ℝ) := by norm_num
        rw [hexponent]
      _ = x ^ (2 : ℕ) := Real.rpow_natCast x 2
  have hnonneg : 0 ≤ p ^ (2 / 3 : ℝ) * l ^ (2 / 3 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hp _) (Real.rpow_nonneg hl _)
  apply (pow_le_pow_iff_left₀ he hnonneg (by decide : (3 : ℕ) ≠ 0)).mp
  rw [mul_pow, hcubed p hp, hcubed l hl]
  exact h

end IncidenceAlgebra


end

section

noncomputable section

namespace IncidenceAlgebra

section

variable {Point Line : Type*} [LinearOrder Point]
variable (P : Finset Point) (L : Finset Line) (onLine : Point → Line → Prop)
variable [DecidableRel onLine]

/-- Every line uses the same point order, so an undirected edge has one orientation. -/
def pointsOn (ℓ : Line) : List Point := (P.filter fun p => onLine p ℓ).sort

private theorem mem_pointsOn {ℓ : Line} {p : Point} :
    p ∈ pointsOn P onLine ℓ ↔ p ∈ P ∧ onLine p ℓ := by
  simp [pointsOn]

private theorem pointsOn_nodup (ℓ : Line) : (pointsOn P onLine ℓ).Nodup :=
  Finset.sort_nodup _ _

private def incidenceList (lines : List Line) : List (Point × Line) :=
  lines.flatMap fun ℓ => (pointsOn P onLine ℓ).map fun p => (p, ℓ)

private theorem incidenceList_nodup {lines : List Line} (hlines : lines.Nodup) :
    (incidenceList P onLine lines).Nodup := by
  induction lines with
  | nil => simp [incidenceList]
  | cons ℓ rest ih =>
    obtain ⟨hℓ, hrest⟩ := List.nodup_cons.mp hlines
    rw [incidenceList, List.flatMap_cons, List.nodup_append]
    refine ⟨List.pairwise_map.mpr ((pointsOn_nodup P onLine ℓ).imp
      (fun hne he => hne (congrArg Prod.fst he))), ih hrest, ?_⟩
    intro x hx y hy hxy
    subst y
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨m, hm, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨q, _, heq⟩ := List.mem_map.mp hy
    have hmℓ : m = ℓ := congrArg Prod.snd heq
    exact hℓ (hmℓ ▸ hm)

private theorem incidenceList_toFinset [DecidableEq Line] :
    (incidenceList P onLine L.toList).toFinset =
      (P.product L).filter (fun x => onLine x.1 x.2) := by
  ext ⟨p, ℓ⟩
  simp [incidenceList, List.mem_flatMap, List.mem_map, mem_pointsOn, and_assoc,
    and_left_comm, and_comm]

private def orderedEdges : List (Point × Point) :=
  (L.toList.map (pointsOn P onLine)).flatMap fun points => points.zip (points.drop 1)

private theorem orderedEdges_nodup
    (hmeets : ∀ ℓ ∈ L, ∀ m ∈ L, ℓ ≠ m →
      ∀ p q, onLine p ℓ → onLine q ℓ → onLine p m → onLine q m → p = q) :
    (orderedEdges P L onLine).Nodup := by
  apply allConsecutivePairs_nodup
  · intro points hp
    obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hp
    exact pointsOn_nodup P onLine ℓ
  · rw [List.pairwise_map]
    apply L.nodup_toList.imp_of_mem
    intro ℓ m hℓ hm hne p q hp hq hp' hq'
    exact hmeets ℓ (Finset.mem_toList.mp hℓ) m (Finset.mem_toList.mp hm) hne p q
      ((mem_pointsOn P onLine).mp hp).2 ((mem_pointsOn P onLine).mp hq).2
      ((mem_pointsOn P onLine).mp hp').2 ((mem_pointsOn P onLine).mp hq').2

private theorem orderedEdges_lt {p q : Point} (h : (p, q) ∈ orderedEdges P L onLine) :
    p < q := by
  obtain ⟨points, hpoints, hpair⟩ := List.mem_flatMap.mp h
  obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hpoints
  exact consecutivePairs_ordered (Finset.sortedLT_sort _).pairwise hpair

private def unorderedEdges : Finset (Sym2 Point) :=
  (orderedEdges P L onLine).toFinset.image fun pq => s(pq.1, pq.2)

/-- The graph joining consecutive vertices of every line. -/
def incidenceGraph : SimpleGraph Point :=
  SimpleGraph.fromEdgeSet (unorderedEdges P L onLine : Set (Sym2 Point))

theorem incidenceGraph_adj_ordered {p q : Point} (hpq : p < q)
    (hadj : (incidenceGraph P L onLine).Adj p q) :
    ∃ ℓ ∈ L, (p, q) ∈ (pointsOn P onLine ℓ).zip ((pointsOn P onLine ℓ).drop 1) := by
  rw [incidenceGraph, SimpleGraph.fromEdgeSet_adj] at hadj
  have hedge := hadj.1
  obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hedge)
  have hab' := List.mem_toFinset.mp hab
  have hordered : (p, q) ∈ orderedEdges P L onLine := by
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab'
    · exact (lt_asymm hpq (orderedEdges_lt P L onLine hab')).elim
  obtain ⟨points, hpoints, hpair⟩ := List.mem_flatMap.mp hordered
  obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hpoints
  exact ⟨ℓ, Finset.mem_toList.mp hℓ, hpair⟩

private theorem incidenceGraph_edgeSet :
    (incidenceGraph P L onLine).edgeSet = unorderedEdges P L onLine := by
  rw [incidenceGraph, SimpleGraph.edgeSet_fromEdgeSet]
  ext edge
  change (edge ∈ (unorderedEdges P L onLine : Set (Sym2 Point)) ∧ edge ∉ Sym2.diagSet) ↔ _
  refine ⟨And.left, fun hedge => ⟨hedge, ?_⟩⟩
  intro hdiag
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hedge)
  exact (ne_of_lt (orderedEdges_lt P L onLine (List.mem_toFinset.mp hpq)))
    (Sym2.mk_isDiag_iff.mp hdiag)

/-- Finite incidences are bounded by the number of graph edges plus the number of lines. -/
theorem incidence_card_le_edge_card_add [DecidableEq Line] [Fintype Point]
    (hmeets : ∀ ℓ ∈ L, ∀ m ∈ L, ℓ ≠ m →
      ∀ p q, onLine p ℓ → onLine q ℓ → onLine p m → onLine q m → p = q)
    [DecidableRel (incidenceGraph P L onLine).Adj] :
    ((P.product L).filter (fun x => onLine x.1 x.2)).card ≤
      (incidenceGraph P L onLine).edgeFinset.card + L.card := by
  have hedge : (incidenceGraph P L onLine).edgeFinset = unorderedEdges P L onLine := by
    apply Finset.coe_injective
    rw [SimpleGraph.coe_edgeFinset, incidenceGraph_edgeSet]
  have himage : (unorderedEdges P L onLine).card = (orderedEdges P L onLine).length := by
    rw [unorderedEdges, Finset.card_image_of_injOn,
      List.toFinset_card_of_nodup (orderedEdges_nodup P L onLine hmeets)]
    rintro ⟨p, q⟩ hpq ⟨r, t⟩ hrt he
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (lt_asymm
        (orderedEdges_lt P L onLine (List.mem_toFinset.mp hpq))
        (orderedEdges_lt P L onLine (List.mem_toFinset.mp hrt))).elim
  rw [← incidenceList_toFinset, List.toFinset_card_of_nodup
    (incidenceList_nodup P onLine L.nodup_toList), hedge, himage, ← Finset.length_toList]
  have hcount := incidences_le_consecutivePairs_add_lines (L.toList.map (pointsOn P onLine))
  simpa [incidenceList, orderedEdges, List.length_flatMap, List.length_flatten,
    List.map_map, Function.comp_def] using hcount

end

section Affine

variable {k V : Type*} [DivisionRing k] [AddCommGroup V] [Module k V]

open Classical in
/-- Specialize the edge bound to affine lines, with the graph on exactly the given points. -/
theorem affine_incidence_card_le_edge_card_add
    (P : Finset V) (L : Finset (AffineSubspace k V)) [LinearOrder ↥P]
    (hline : ∀ ℓ ∈ L, ∃ a b : V, ℓ = affineSpan k ({a, b} : Set V)) :
    ((P.product L).filter (fun x => x.1 ∈ x.2)).card ≤
      (incidenceGraph Finset.univ L (fun (p : ↥P) ℓ => (p : V) ∈ ℓ)).edgeFinset.card +
        L.card := by
  classical
  let onLine (p : ↥P) (ℓ : AffineSubspace k V) := (p : V) ∈ ℓ
  let fromSubtype := (Finset.univ.product L).filter (fun x => onLine x.1 x.2)
  let incidences := (P.product L).filter (fun x => x.1 ∈ x.2)
  have hcard : fromSubtype.card = incidences.card := by
    apply Finset.card_bij (fun x _ => ((x.1 : V), x.2))
    · rintro ⟨p, ℓ⟩ h
      simpa [fromSubtype, incidences, onLine, p.property] using h
    · rintro ⟨p, ℓ⟩ _ ⟨q, m⟩ _ he
      exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
        (congrArg (fun x : V × AffineSubspace k V => x.2) he)
    · rintro ⟨p, ℓ⟩ h
      have h' : (p ∈ P ∧ ℓ ∈ L) ∧ p ∈ ℓ := by simpa [incidences] using h
      refine ⟨(⟨p, h'.1.1⟩, ℓ), ?_, rfl⟩
      simpa [fromSubtype, onLine] using And.intro h'.1.2 h'.2
  change incidences.card ≤ (incidenceGraph Finset.univ L onLine).edgeFinset.card + L.card
  rw [← hcard]
  apply incidence_card_le_edge_card_add Finset.univ L onLine
  intro ℓ hℓ m hm hne p q hp hq hp' hq'
  by_contra hpq
  exact hne (line_eq_of_two_points (hline ℓ hℓ) (hline m hm) hp hq hp' hq'
    (fun he => hpq (Subtype.ext he)))

end Affine

end IncidenceAlgebra


end

end

section

namespace IncidenceAlgebra

open Function Set

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def planeCoordinates (p : Plane) : ℝ × ℝ := (p 0, p 1)

theorem planeCoordinates_injective : Injective planeCoordinates := by
  intro p q h
  apply PiLp.ext
  intro i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private theorem planeCoordinates_continuous : Continuous planeCoordinates :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).continuous.prodMk
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).continuous

private def planeKey (p : Plane) : ℝ ×ₗ ℝ := toLex (planeCoordinates p)

noncomputable abbrev planeOrder (P : Finset Plane) : LinearOrder ↥P :=
  LinearOrder.lift' (fun p => planeKey p)
    (toLex.injective.comp (planeCoordinates_injective.comp Subtype.coe_injective))

noncomputable abbrev planeLT (P : Finset Plane) : LT ↥P := (planeOrder P).toLT
noncomputable abbrev planeLE (P : Finset Plane) : LE ↥P := (planeOrder P).toLE
noncomputable abbrev planePartialOrder (P : Finset Plane) : PartialOrder ↥P :=
  (planeOrder P).toPartialOrder
noncomputable abbrev planePreorder (P : Finset Plane) : Preorder ↥P :=
  (planeOrder P).toPartialOrder.toPreorder

attribute [local instance 2000] planeOrder planeLT planeLE planePartialOrder planePreorder

private theorem lt_iff_coordinates {p q : Plane} :
    planeKey p < planeKey q ↔ p 0 < q 0 ∨ p 0 = q 0 ∧ p 1 < q 1 :=
  Prod.Lex.toLex_lt_toLex

private theorem between_of_segment {p q w : Plane}
    (hpq : planeKey p < planeKey q) (hwp : w ≠ p) (hwq : w ≠ q)
    (hw : w ∈ segment ℝ p q) :
    planeKey p < planeKey w ∧ planeKey w < planeKey q := by
  obtain ⟨a, b, ha, hb, hab, h⟩ := hw
  have ha' : 0 < a := by
    apply lt_of_le_of_ne ha
    intro ha0
    apply hwq
    have hb1 : b = 1 := by linarith
    simpa [← ha0, hb1] using h.symm
  have hb' : 0 < b := by
    apply lt_of_le_of_ne hb
    intro hb0
    apply hwp
    have ha1 : a = 1 := by linarith
    simpa [ha1, ← hb0] using h.symm
  have hcoord (i : Fin 2) : a * p i + b * q i = w i := by
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using congrArg (fun x : Plane => x i) h
  have hbetween (i : Fin 2) (hi : p i < q i) : p i < w i ∧ w i < q i := by
    have hl := mul_pos hb' (sub_pos.mpr hi)
    have hr := mul_pos ha' (sub_pos.mpr hi)
    have hp := congrArg (fun t : ℝ => t * p i) hab
    have hq := congrArg (fun t : ℝ => t * q i) hab
    constructor <;> nlinarith [hcoord i]
  rcases lt_iff_coordinates.mp hpq with h0 | ⟨h0, h1⟩
  · exact ⟨lt_iff_coordinates.mpr (.inl (hbetween 0 h0).1),
      lt_iff_coordinates.mpr (.inl (hbetween 0 h0).2)⟩
  · have hw0 : w 0 = p 0 := by
      rw [← hcoord 0, ← h0, ← add_mul, hab, one_mul]
    exact ⟨lt_iff_coordinates.mpr (.inr ⟨hw0.symm, (hbetween 1 h1).1⟩),
      lt_iff_coordinates.mpr (.inr ⟨hw0.trans h0, (hbetween 1 h1).2⟩)⟩

open Classical in
noncomputable def planeIncidenceGraph (P : Finset Plane) (L : Finset (AffineSubspace ℝ Plane)) :
    SimpleGraph ↥P :=
  incidenceGraph Finset.univ L (fun (p : ↥P) ℓ => (p : Plane) ∈ ℓ)

private theorem segment_subset_line {ℓ : AffineSubspace ℝ Plane} {u v : Plane}
    (hu : u ∈ ℓ) (hv : v ∈ ℓ) : segment ℝ u v ⊆ ℓ := by
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, _, rfl⟩
  exact AffineMap.lineMap_mem t hu hv

open Classical in
/-- The straight segment for an incidence edge contains no other vertex of the graph. -/
theorem planeIncidenceGraph_no_vertex_on_segment
    {P : Finset Plane} {L : Finset (AffineSubspace ℝ Plane)} {p q w : ↥P}
    (hadj : (planeIncidenceGraph P L).Adj p q) (hwp : w ≠ p) (hwq : w ≠ q) :
    (w : Plane) ∉ segment ℝ (p : Plane) (q : Plane) := by
  have ordered {u v : ↥P} (huv : u < v) (he : (planeIncidenceGraph P L).Adj u v)
      (hwu : w ≠ u) (hwv : w ≠ v) : (w : Plane) ∉ segment ℝ (u : Plane) (v : Plane) := by
    intro hw
    let onLine (x : ↥P) (ℓ : AffineSubspace ℝ Plane) := (x : Plane) ∈ ℓ
    obtain ⟨ℓ, _, hpairs⟩ := incidenceGraph_adj_ordered Finset.univ L onLine huv he
    have huv' := List.of_mem_zip hpairs
    have hu : (u : Plane) ∈ ℓ := by simpa [pointsOn, onLine] using huv'.1
    have hv : (v : Plane) ∈ ℓ := by simpa [pointsOn, onLine] using List.mem_of_mem_drop huv'.2
    have hwℓ := segment_subset_line hu hv hw
    have hlisted : w ∈ pointsOn Finset.univ onLine ℓ := by simpa [pointsOn, onLine] using hwℓ
    exact consecutivePairs_no_between lt_asymm (Finset.sortedLT_sort _).pairwise hpairs hlisted
      (between_of_segment huv (fun h => hwu (Subtype.ext h)) (fun h => hwv (Subtype.ext h)) hw)
  rcases lt_or_gt_of_ne hadj.ne with hpq | hqp
  · exact ordered hpq hadj hwp hwq
  · rw [segment_symm]
    exact ordered hqp hadj.symm hwq hwp

/-- Drawings use paths in the two real coordinates of the Euclidean plane. -/
noncomputable def planeEdgePath (u v : Plane) : Path (planeCoordinates u) (planeCoordinates v) :=
  (Path.segment u v).map planeCoordinates_continuous

theorem planeEdgePath_injective {u v : Plane} (hne : u ≠ v) :
    Injective (planeEdgePath u v) :=
  planeCoordinates_injective.comp (Path.segment_injective_of_ne hne)

theorem planeEdgePath_range (u v : Plane) :
    range (planeEdgePath u v) = planeCoordinates '' segment ℝ u v := by
  rw [← Path.range_segment]
  exact range_comp planeCoordinates (Path.segment u v)

theorem planeEdgePath_range_symm (u v : Plane) :
    range (planeEdgePath u v) = range (planeEdgePath v u) := by
  rw [planeEdgePath_range, planeEdgePath_range, segment_symm]

theorem planeIncidenceGraph_no_vertex_on_path
    {P : Finset Plane} {L : Finset (AffineSubspace ℝ Plane)} {p q w : ↥P}
    (hadj : (planeIncidenceGraph P L).Adj p q) (hwp : w ≠ p) (hwq : w ≠ q) :
    planeCoordinates (w : Plane) ∉ range (planeEdgePath (p : Plane) (q : Plane)) := by
  rw [planeEdgePath_range]
  rintro ⟨x, hx, he⟩
  exact planeIncidenceGraph_no_vertex_on_segment hadj hwp hwq
    (planeCoordinates_injective he ▸ hx)

private theorem consecutive_same_list_eq {P : Finset Plane} {p q r s : ↥P}
    {points : List ↥P} {x : Plane} (hsorted : points.Pairwise (· < ·))
    (hpq : (p, q) ∈ points.zip (points.drop 1))
    (hrs : (r, s) ∈ points.zip (points.drop 1))
    (hpx : planeKey (p : Plane) < planeKey x) (hxq : planeKey x < planeKey (q : Plane))
    (hrx : planeKey (r : Plane) < planeKey x) (hxs : planeKey x < planeKey (s : Plane)) :
    (p, q) = (r, s) := by
  obtain ⟨hp, hq⟩ := List.of_mem_zip hpq
  obtain ⟨hr, hs⟩ := List.of_mem_zip hrs
  have hrq : planeKey (r : Plane) < planeKey (q : Plane) := lt_trans hrx hxq
  have hps : planeKey (p : Plane) < planeKey (s : Plane) := lt_trans hpx hxs
  have hpq' : planeKey (p : Plane) < planeKey (q : Plane) := lt_trans hpx hxq
  rcases lt_trichotomy p r with hpr | rfl | hrp
  · exact (consecutivePairs_no_between lt_asymm hsorted hpq hr ⟨hpr, hrq⟩).elim
  · rcases lt_trichotomy q s with hqs | rfl | hsq
    · exact (consecutivePairs_no_between lt_asymm hsorted hrs (List.mem_of_mem_drop hq)
        ⟨hpq', hqs⟩).elim
    · rfl
    · exact (consecutivePairs_no_between lt_asymm hsorted hpq (List.mem_of_mem_drop hs)
        ⟨hps, hsq⟩).elim
  · exact (consecutivePairs_no_between lt_asymm hsorted hrs hp ⟨hrp, hps⟩).elim

open Classical in
/-- Two distinct edges have at most one common point away from the vertices. -/
theorem planeIncidenceGraph_crossings_subsingleton
    {P : Finset Plane} {L : Finset (AffineSubspace ℝ Plane)} {p q r s : ↥P}
    (hline : ∀ ℓ ∈ L, ∃ a b : Plane, ℓ = affineSpan ℝ ({a, b} : Set Plane))
    (hpq : p < q) (hrs : r < s) (hne : (p, q) ≠ (r, s))
    (h₁ : (planeIncidenceGraph P L).Adj p q) (h₂ : (planeIncidenceGraph P L).Adj r s) :
    ((range (planeEdgePath (p : Plane) (q : Plane)) ∩
      range (planeEdgePath (r : Plane) (s : Plane))) \
      range (fun w : ↥P => planeCoordinates (w : Plane))).Subsingleton := by
  let onLine (u : ↥P) (ℓ : AffineSubspace ℝ Plane) := (u : Plane) ∈ ℓ
  obtain ⟨ℓ, hℓ, hpair₁⟩ := incidenceGraph_adj_ordered Finset.univ L onLine hpq h₁
  obtain ⟨m, hm, hpair₂⟩ := incidenceGraph_adj_ordered Finset.univ L onLine hrs h₂
  rw [planeEdgePath_range, planeEdgePath_range, ← image_inter planeCoordinates_injective]
  rintro _ ⟨⟨x, ⟨hxpq, hxrs⟩, rfl⟩, hxv⟩ _ ⟨⟨y, ⟨hypq, hyrs⟩, rfl⟩, _⟩
  have hxne (w : ↥P) : x ≠ (w : Plane) := by
    intro he
    exact hxv ⟨w, congrArg planeCoordinates he.symm⟩
  by_cases hℓm : ℓ = m
  · subst m
    have hb₁ := between_of_segment hpq (hxne p) (hxne q) hxpq
    have hb₂ := between_of_segment hrs (hxne r) (hxne s) hxrs
    exact (hne (consecutive_same_list_eq (Finset.sortedLT_sort _).pairwise hpair₁ hpair₂
      hb₁.1 hb₁.2 hb₂.1 hb₂.2)).elim
  · obtain ⟨hp, hq⟩ := List.of_mem_zip hpair₁
    obtain ⟨hr, hs⟩ := List.of_mem_zip hpair₂
    have hsub₁ : segment ℝ (p : Plane) (q : Plane) ⊆ ℓ :=
      segment_subset_line (by simpa [pointsOn, onLine] using hp)
        (by simpa [pointsOn, onLine] using List.mem_of_mem_drop hq)
    have hsub₂ : segment ℝ (r : Plane) (s : Plane) ⊆ m :=
      segment_subset_line (by simpa [pointsOn, onLine] using hr)
        (by simpa [pointsOn, onLine] using List.mem_of_mem_drop hs)
    congr 1
    by_contra hxy
    exact hℓm (line_eq_of_two_points (hline ℓ hℓ) (hline m hm)
      (hsub₁ hxpq) (hsub₁ hypq) (hsub₂ hxrs) (hsub₂ hyrs) hxy)

/-- The two edge paths have a finite intersection, including any shared vertex. -/
theorem planeIncidenceGraph_finite_intersection
    {P : Finset Plane} {L : Finset (AffineSubspace ℝ Plane)} {p q r s : ↥P}
    (hline : ∀ ℓ ∈ L, ∃ a b : Plane, ℓ = affineSpan ℝ ({a, b} : Set Plane))
    (h₁ : (planeIncidenceGraph P L).Adj p q) (h₂ : (planeIncidenceGraph P L).Adj r s)
    (hne : ({p, q} : Set ↥P) ≠ {r, s}) :
    (range (planeEdgePath (p : Plane) (q : Plane)) ∩
      range (planeEdgePath (r : Plane) (s : Plane))).Finite := by
  wlog hpq : p < q generalizing p q with orderedLeft
  · rw [planeEdgePath_range_symm (p : Plane) (q : Plane)]
    exact orderedLeft h₁.symm (by simpa only [Set.pair_comm q p] using hne)
      (lt_of_le_of_ne (le_of_not_gt hpq) h₁.ne.symm)
  wlog hrs : r < s generalizing r s with orderedRight
  · rw [planeEdgePath_range_symm (r : Plane) (s : Plane)]
    exact orderedRight h₂.symm (by simpa only [Set.pair_comm s r] using hne)
      (lt_of_le_of_ne (le_of_not_gt hrs) h₂.ne.symm)
  have hpairs : (p, q) ≠ (r, s) := by
    intro he
    cases he
    exact hne rfl
  exact (planeIncidenceGraph_crossings_subsingleton hline hpq hrs hpairs h₁ h₂).finite.of_sdiff
    (finite_range (fun w : ↥P => planeCoordinates (w : Plane)))

open Classical in
/-- The endpoints appear consecutively in the ordered list of graph vertices on the line. -/
def planeConsecutiveOn {P : Finset Plane} (ℓ : AffineSubspace ℝ Plane) (p q : ↥P) : Prop :=
  let points := pointsOn Finset.univ (fun (u : ↥P) (m : AffineSubspace ℝ Plane) => (u : Plane) ∈ m) ℓ
  (p, q) ∈ points.zip (points.drop 1)

open Classical in
theorem planeIncidenceGraph_support {P : Finset Plane} {L : Finset (AffineSubspace ℝ Plane)}
    {p q : ↥P} (hpq : p < q) (hadj : (planeIncidenceGraph P L).Adj p q) :
    ∃ ℓ ∈ L, planeConsecutiveOn ℓ p q :=
  incidenceGraph_adj_ordered Finset.univ L (fun (u : ↥P) m => (u : Plane) ∈ m) hpq hadj

theorem planeConsecutiveOn_path_subset {P : Finset Plane} {ℓ : AffineSubspace ℝ Plane}
    {p q : ↥P} (hpq : planeConsecutiveOn ℓ p q) :
    range (planeEdgePath (p : Plane) (q : Plane)) ⊆ planeCoordinates '' (ℓ : Set Plane) := by
  classical
  unfold planeConsecutiveOn at hpq
  obtain ⟨hp, hq⟩ := List.of_mem_zip hpq
  rw [planeEdgePath_range]
  apply image_mono
  exact segment_subset_line (by simpa [pointsOn] using hp)
    (by simpa [pointsOn] using List.mem_of_mem_drop hq)

theorem planeConsecutiveOn_eq_of_intersection {P : Finset Plane} {ℓ : AffineSubspace ℝ Plane}
    {p q r s : ↥P} (hpq : planeConsecutiveOn ℓ p q) (hrs : planeConsecutiveOn ℓ r s)
    {x : ℝ × ℝ} (hx₁ : x ∈ range (planeEdgePath (p : Plane) (q : Plane)))
    (hx₂ : x ∈ range (planeEdgePath (r : Plane) (s : Plane)))
    (hxv : x ∉ range (fun w : ↥P => planeCoordinates (w : Plane))) :
    (p, q) = (r, s) := by
  classical
  rw [planeEdgePath_range] at hx₁ hx₂
  obtain ⟨y, hy, rfl⟩ := hx₁
  obtain ⟨z, hz, he⟩ := hx₂
  have hz' : y ∈ segment ℝ (r : Plane) (s : Plane) := planeCoordinates_injective he ▸ hz
  have hne (w : ↥P) : y ≠ (w : Plane) := by
    intro he
    exact hxv ⟨w, congrArg planeCoordinates he.symm⟩
  unfold planeConsecutiveOn at hpq hrs
  have hsorted := (Finset.sortedLT_sort
    ((Finset.univ : Finset ↥P).filter fun (w : ↥P) => (w : Plane) ∈ ℓ)).pairwise
  have hpq' : p < q := consecutivePairs_ordered hsorted hpq
  have hrs' : r < s := consecutivePairs_ordered hsorted hrs
  have hleft := between_of_segment hpq' (hne p) (hne q) hy
  have hright := between_of_segment hrs' (hne r) (hne s) hz'
  exact consecutive_same_list_eq hsorted hpq hrs hleft.1 hleft.2 hright.1 hright.2

end IncidenceAlgebra


end

section

noncomputable section

namespace IncidenceAlgebra

open Function Set

attribute [local instance 2000] planeOrder planeLT planeLE planePartialOrder planePreorder

private def planeIndex (P : Finset Plane) (p : ↥P) : ℕ :=
  ((Fintype.orderIsoFinOfCardEq ↥P rfl).symm p).val

private theorem planeIndex_strictMono (P : Finset Plane) : StrictMono (planeIndex P) :=
  (Fintype.orderIsoFinOfCardEq ↥P rfl).symm.strictMono

private abbrev Crossing (P : Finset Plane) := (ℝ × ℝ) × ↥P × ↥P × ↥P × ↥P

private def planeVertices (P : Finset Plane) : ↥P → ℝ × ℝ :=
  fun p => planeCoordinates (p : Plane)

private def planeCrossings (P : Finset Plane) (L : Finset (AffineSubspace ℝ Plane)) :
    Set (Crossing P) :=
  { (x, p, q, r, s) |
    (planeIncidenceGraph P L).Adj p q ∧ (planeIncidenceGraph P L).Adj r s ∧
    planeIndex P p < planeIndex P q ∧ planeIndex P r < planeIndex P s ∧
    (planeIndex P p < planeIndex P r ∨
      (planeIndex P p = planeIndex P r ∧ planeIndex P q < planeIndex P s)) ∧
    ({p, q} : Set ↥P) ≠ {r, s} ∧
    x ∈ range (planeEdgePath (p : Plane) (q : Plane)) ∧
    x ∈ range (planeEdgePath (r : Plane) (s : Plane)) ∧ x ∉ range (planeVertices P) }

private theorem planeCrossings_finite (P : Finset Plane) (L : Finset (AffineSubspace ℝ Plane))
    (hline : ∀ ℓ ∈ L, ∃ a b : Plane, ℓ = affineSpan ℝ ({a, b} : Set Plane)) :
    (planeCrossings P L).Finite := by
  let Edges := {e : ↥P × ↥P × ↥P × ↥P //
    (planeIncidenceGraph P L).Adj e.1 e.2.1 ∧
    (planeIncidenceGraph P L).Adj e.2.2.1 e.2.2.2 ∧
    ({e.1, e.2.1} : Set ↥P) ≠ {e.2.2.1, e.2.2.2}}
  let fiber (e : Edges) : Set (Crossing P) :=
    (fun x => (x, e.val)) ''
      (range (planeEdgePath (e.val.1 : Plane) (e.val.2.1 : Plane)) ∩
      range (planeEdgePath (e.val.2.2.1 : Plane) (e.val.2.2.2 : Plane)))
  have hfiber (e : Edges) : (fiber e).Finite :=
    (planeIncidenceGraph_finite_intersection hline e.property.1 e.property.2.1
      e.property.2.2).image _
  refine (finite_iUnion hfiber).subset ?_
  rintro ⟨x, p, q, r, s⟩ hx
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at hx
  obtain ⟨hpq, hrs, _, _, _, hne, hxpq, hxrs, _⟩ := hx
  exact mem_iUnion.mpr ⟨⟨(p, q, r, s), hpq, hrs, hne⟩, x, ⟨hxpq, hxrs⟩, rfl⟩

/-- The drawing joining consecutive points on each input line. -/
def planeIncidenceDrawing (P : Finset Plane) (L : Finset (AffineSubspace ℝ Plane))
    (hline : ∀ ℓ ∈ L, ∃ a b : Plane, ℓ = affineSpan ℝ ({a, b} : Set Plane)) :
    GraphDrawing (planeIncidenceGraph P L) := by
  classical
  exact
    { ind := planeIndex P
      ind_injective := (planeIndex_strictMono P).injective
      vertexMap := planeVertices P
      vertexMap_injective := planeCoordinates_injective.comp Subtype.coe_injective
      edgeArc := fun {u v} _ => planeEdgePath (u : Plane) (v : Plane)
      no_self_cross := fun _ _ h => planeEdgePath_injective (fun he => h.ne (Subtype.ext he))
      no_vertex_on_edge := fun _ _ _ => planeIncidenceGraph_no_vertex_on_path
      no_double_edge := fun u v _ => planeEdgePath_range_symm (u : Plane) (v : Plane)
      finite_crossings := fun _ _ _ _ => planeIncidenceGraph_finite_intersection hline
      crossings := (planeCrossings_finite P L hline).toFinset
      crossings_spec := by
        intro x p q r s
        rw [Set.Finite.mem_toFinset]
        change _ ∧ _ ∧ _ ↔ _
        exact ⟨fun ⟨h₁, h₂, hc⟩ => ⟨h₁, h₂, hc⟩, fun ⟨h₁, h₂, hc⟩ => ⟨h₁, h₂, hc⟩⟩ }

private theorem lineImages_inter_subsingleton {ℓ m : AffineSubspace ℝ Plane}
    (hℓ : ∃ a b : Plane, ℓ = affineSpan ℝ ({a, b} : Set Plane))
    (hm : ∃ a b : Plane, m = affineSpan ℝ ({a, b} : Set Plane)) (hne : ℓ ≠ m) :
    ((planeCoordinates '' (ℓ : Set Plane)) ∩ (planeCoordinates '' (m : Set Plane))).Subsingleton := by
  rw [← image_inter planeCoordinates_injective]
  apply Set.Subsingleton.image
  intro x hx y hy
  by_contra hxy
  exact hne (line_eq_of_two_points hℓ hm hx.1 hy.1 hx.2 hy.2 hxy)

/-- Each crossing of the incidence drawing uses four distinct graph vertices. -/
theorem planeIncidenceDrawing_crossing_disjoint
    {P : Finset Plane} {L : Finset (AffineSubspace ℝ Plane)}
    (hline : ∀ ℓ ∈ L, ∃ a b : Plane, ℓ = affineSpan ℝ ({a, b} : Set Plane))
    {x : ℝ × ℝ} {p q r s : ↥P}
    (hx : (x, p, q, r, s) ∈ (planeIncidenceDrawing P L hline).crossings) :
    Disjoint ({p, q} : Finset ↥P) {r, s} := by
  classical
  have hc := ((planeIncidenceDrawing P L hline).crossings_spec x p q r s).mp hx
  obtain ⟨hpq, hrs, hpq', hrs', _, hdistinct, hxpq, hxrs, hxv⟩ := hc
  change planeIndex P p < planeIndex P q at hpq'
  change planeIndex P r < planeIndex P s at hrs'
  have hxpq' : x ∈ range (planeEdgePath (p : Plane) (q : Plane)) := hxpq
  have hxrs' : x ∈ range (planeEdgePath (r : Plane) (s : Plane)) := hxrs
  obtain ⟨ℓ, hℓ, hleft⟩ := planeIncidenceGraph_support
    ((planeIndex_strictMono P).lt_iff_lt.mp hpq') hpq
  obtain ⟨m, hm, hright⟩ := planeIncidenceGraph_support
    ((planeIndex_strictMono P).lt_iff_lt.mp hrs') hrs
  have hne : ℓ ≠ m := by
    intro he
    subst m
    cases planeConsecutiveOn_eq_of_intersection hleft hright hxpq' hxrs' hxv
    exact hdistinct rfl
  have endpointOn {a b w : ↥P} {k : AffineSubspace ℝ Plane}
      (hk : planeConsecutiveOn k a b) (hw : w ∈ ({a, b} : Finset ↥P)) :
      planeCoordinates (w : Plane) ∈ planeCoordinates '' (k : Set Plane) := by
    apply planeConsecutiveOn_path_subset hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with he | he
    · rw [he]
      exact ⟨0, (planeEdgePath (a : Plane) (b : Plane)).source⟩
    · rw [he]
      exact ⟨1, (planeEdgePath (a : Plane) (b : Plane)).target⟩
  apply Finset.disjoint_left.mpr
  intro w hw₁ hw₂
  apply hxv
  refine ⟨w, ?_⟩
  exact lineImages_inter_subsingleton (hline ℓ hℓ) (hline m hm) hne
    ⟨endpointOn hleft hw₁, endpointOn hright hw₂⟩
    ⟨planeConsecutiveOn_path_subset hleft hxpq', planeConsecutiveOn_path_subset hright hxrs'⟩

/-- Every crossing tuple is determined by its ordered pair of supporting input lines. -/
theorem planeIncidenceDrawing_numCrossings_le (P : Finset Plane)
    (L : Finset (AffineSubspace ℝ Plane))
    (hline : ∀ ℓ ∈ L, ∃ a b : Plane, ℓ = affineSpan ℝ ({a, b} : Set Plane)) :
    (planeIncidenceDrawing P L hline).numCrossings ≤ L.card ^ 2 := by
  classical
  let crossings := (planeCrossings_finite P L hline).toFinset
  have memCrossings {z : Crossing P} (hz : z ∈ crossings) : z ∈ planeCrossings P L :=
    (planeCrossings_finite P L hline).mem_toFinset.mp hz
  have support (z : ↥crossings) : ∃ a : ↥L × ↥L,
      (a.1 : AffineSubspace ℝ Plane) ≠ a.2 ∧
      planeConsecutiveOn a.1 z.val.2.1 z.val.2.2.1 ∧
      planeConsecutiveOn a.2 z.val.2.2.2.1 z.val.2.2.2.2 := by
    rcases z with ⟨⟨x, p, q, r, s⟩, hz⟩
    have hc := memCrossings hz
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at hc
    obtain ⟨hpq, hrs, hlt₁, hlt₂, _, hne, hxpq, hxrs, hxv⟩ := hc
    obtain ⟨ℓ, hℓ, hs₁⟩ := planeIncidenceGraph_support
      ((planeIndex_strictMono P).lt_iff_lt.mp hlt₁) hpq
    obtain ⟨m, hm, hs₂⟩ := planeIncidenceGraph_support
      ((planeIndex_strictMono P).lt_iff_lt.mp hlt₂) hrs
    refine ⟨(⟨ℓ, hℓ⟩, ⟨m, hm⟩), ?_, hs₁, hs₂⟩
    intro he
    change ℓ = m at he
    subst m
    have hpairs := planeConsecutiveOn_eq_of_intersection hs₁ hs₂ hxpq hxrs hxv
    cases hpairs
    exact hne rfl
  choose toLines toLines_spec using support
  have hinj : Injective toLines := by
    rintro ⟨⟨x, p, q, r, s⟩, hx⟩ ⟨⟨y, p', q', r', s'⟩, hy⟩ he
    have hxlines := toLines_spec ⟨(x, p, q, r, s), hx⟩
    have hylines := toLines_spec ⟨(y, p', q', r', s'), hy⟩
    let a := toLines ⟨(x, p, q, r, s), hx⟩
    rw [← he] at hylines
    have hxc := memCrossings hx
    have hyc := memCrossings hy
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at hxc hyc
    obtain ⟨_, _, _, _, _, _, hxpq, hxrs, hxv⟩ := hxc
    obtain ⟨_, _, _, _, _, _, hypq, hyrs, _⟩ := hyc
    have hxy : x = y := lineImages_inter_subsingleton
      (hline a.1 a.1.property) (hline a.2 a.2.property) hxlines.1
      ⟨planeConsecutiveOn_path_subset hxlines.2.1 hxpq,
        planeConsecutiveOn_path_subset hxlines.2.2 hxrs⟩
      ⟨planeConsecutiveOn_path_subset hylines.2.1 hypq,
        planeConsecutiveOn_path_subset hylines.2.2 hyrs⟩
    subst y
    have hleft := planeConsecutiveOn_eq_of_intersection hxlines.2.1 hylines.2.1 hxpq hypq hxv
    have hright := planeConsecutiveOn_eq_of_intersection hxlines.2.2 hylines.2.2 hxrs hyrs hxv
    apply Subtype.ext
    cases hleft
    cases hright
    rfl
  change crossings.card ≤ L.card ^ 2
  simpa only [Fintype.card_coe, Fintype.card_prod, pow_two] using
    Fintype.card_le_of_injective toLines hinj

/-- The minimum over drawings is bounded by the straight-line drawing. -/
theorem planeIncidenceGraph_crossingNumber_le (P : Finset Plane)
    (L : Finset (AffineSubspace ℝ Plane))
    (hline : ∀ ℓ ∈ L, ∃ a b : Plane, ℓ = affineSpan ℝ ({a, b} : Set Plane)) :
    CrossingNumber (planeIncidenceGraph P L) ≤ ((L.card ^ 2 : ℕ) : ℕ∞) :=
  (iInf_le _ (planeIncidenceDrawing P L hline)).trans
    (by exact_mod_cast planeIncidenceDrawing_numCrossings_le P L hline)

end IncidenceAlgebra



end

end

section

noncomputable section

open Set Function

namespace PlanarSweep

/-- A crossing-free edge subset of a straight-line drawing has at
most three times as many edges as the number of vertices supporting it. -/
theorem straightLine_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : GraphDrawing G)
    (hstraight : ∀ u v : V, ∀ h : G.Adj u v,
      range (D.edgeArc h).toFun = segment ℝ (D.vertexMap u) (D.vertexMap v))
    (t : Finset V) (E : Finset (Sym2 V))
    (hsub : E ⊆ G.edgeFinset) (hends : ∀ e ∈ E, e.toFinset ⊆ t)
    (hfree : ∀ x ∈ D.crossings, CrossingDeletion.firstEdge x ∉ E ∨ CrossingDeletion.secondEdge x ∉ E) :
    E.card ≤ 3 * t.card := by
  classical
  obtain ⟨k, hk⟩ := exists_separating_shear D.vertexMap_injective
  let point (v : V) := shear k (D.vertexMap v)
  have hpointX : Injective (fun v => (point v).1) := hk
  have hpoint : Injective point := fun _ _ he => hpointX (congrArg Prod.fst he)
  have orient (e : ↥E) : ∃ u v : V, s(u, v) = e.val ∧ (point u).1 < (point v).1 := by
    let u := e.val.out.1
    let v := e.val.out.2
    have heq : s(u, v) = e.val := e.val.out_eq
    have huv : G.Adj u v :=
      SimpleGraph.mem_edgeFinset.mp (heq ▸ hsub e.property)
    rcases lt_or_gt_of_ne (fun h => huv.ne (hpointX h)) with h | h
    · exact ⟨u, v, heq, h⟩
    · exact ⟨v, u, Sym2.eq_swap.trans heq, h⟩
  choose left right orient using orient
  let edge (e : ↥E) : SweepEdge := ⟨point (left e), point (right e), (orient e).2⟩
  have hedge : Injective edge := by
    intro e f heq
    have hl := hpoint (congrArg SweepEdge.start heq)
    have hr := hpoint (congrArg SweepEdge.finish heq)
    apply Subtype.ext
    rw [← (orient e).1, ← (orient f).1, hl, hr]
  have hadj (e : ↥E) : G.Adj (left e) (right e) :=
    SimpleGraph.mem_edgeFinset.mp (by rw [(orient e).1]; exact hsub e.property :
      s(left e, right e) ∈ G.edgeFinset)
  have hend (e : ↥E) : left e ∈ t ∧ right e ∈ t := by
    have h := hends e e.property
    rw [← (orient e).1, Sym2.toFinset_mk_eq] at h
    exact ⟨h (Finset.mem_insert_self _ _), h (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have hrange (e : ↥E) : segment ℝ (edge e).start (edge e).finish =
      shear k '' range (D.edgeArc (hadj e)).toFun := by
    rw [hstraight]
    exact (shear_image_segment k _ _).symm
  let S : SweepDrawing :=
    { vertices := t.image point
      edges := Finset.univ.image edge
      distinctAbscissae := by
        intro a ha b hb heq
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (show a ∈ t.image point from ha)
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (show b ∈ t.image point from hb)
        exact congrArg point (hpointX heq)
      endpoints := by
        intro a ha
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ha
        exact ⟨Finset.mem_image_of_mem point (hend e).1, Finset.mem_image_of_mem point (hend e).2⟩
      vertexOnEdge := by
        intro a ha v hv hm
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
        rw [hrange e] at hm
        obtain ⟨q, hq, hqeq⟩ := hm
        have hqw : q = D.vertexMap w := shear_injective k hqeq
        subst q
        by_contra! h
        exact D.no_vertex_on_edge _ _ _ (hadj e)
          (fun he => h.1 (congrArg point he)) (fun he => h.2 (congrArg point he)) hq
      vertexAtIntersection := by
        intro a ha b hb hne q hqa hqb
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hb
        rw [hrange e] at hqa
        rw [hrange f] at hqb
        obtain ⟨p, hp, rfl⟩ := hqa
        obtain ⟨p', hp', hpEq⟩ := hqb
        obtain rfl := shear_injective k hpEq
        have he : s(left e, right e) ∈ E := by rw [(orient e).1]; exact e.property
        have hf : s(left f, right f) ∈ E := by rw [(orient f).1]; exact f.property
        have hne' : s(left e, right e) ≠ s(left f, right f) := by
          rw [(orient e).1, (orient f).1]
          exact fun heq => hne (congrArg edge (Subtype.ext heq))
        obtain ⟨w, hw, _, rfl⟩ :=
          CrossingDeletion.common_endpoint_of_intersection D hfree (hadj e) (hadj f) he hf hne' hp hp'
        apply Finset.mem_image_of_mem point
        apply hends _ he
        exact Sym2.mem_toFinset.mpr hw }
  have hE : S.edges.card = E.card := by
    change (Finset.univ.image edge).card = E.card
    rw [Finset.card_image_of_injective _ hedge, Finset.card_univ, Fintype.card_coe]
  have ht : S.vertices.card = t.card := Finset.card_image_of_injective _ hpoint
  rw [← hE, ← ht]
  exact S.card_edges_le_three_mul

end PlanarSweep


end

end

section

noncomputable section

namespace IncidenceAlgebra

open Set
open scoped Classical

attribute [local instance 2000] planeOrder planeLT planeLE planePartialOrder planePreorder

/-- A cubic crossing lower bound for the incidence drawing suffices for Szemerédi–Trotter. -/
theorem szemerediTrotter_of_incidence_crossing_inequality
    (hcross : ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset Plane) (L : Finset (AffineSubspace ℝ Plane))
        (hline : ∀ ℓ ∈ L, ∃ a b : Plane, ℓ = affineSpan ℝ ({a, b} : Set Plane)),
        4 * Fintype.card ↥P ≤ (planeIncidenceGraph P L).edgeFinset.card →
          C * ((planeIncidenceGraph P L).edgeFinset.card : ℝ) ^ 3 / (P.card : ℝ) ^ 2 ≤
            ((planeIncidenceDrawing P L hline).numCrossings : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Finset Plane, ∀ L : Finset (AffineSubspace ℝ Plane),
        (∀ ℓ ∈ L, ∃ a b : Plane, a ≠ b ∧ ℓ = affineSpan ℝ ({a, b} : Set Plane)) →
        let I : ℕ := by
          classical
          exact ((P.product L).filter fun x => x.1 ∈ x.2).card
        (I : ℝ) ≤ C * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) +
          (P.card : ℝ) + (L.card : ℝ)) := by
  classical
  obtain ⟨C, hC, hcross⟩ := hcross
  let K : ℝ := max 4 (1 / C)
  have hK4 : 4 ≤ K := le_max_left _ _
  have hK1 : 1 ≤ K := by linarith
  have hK : 0 < K := by linarith
  have hCK : 1 ≤ C * K := by
    have h : 1 / C ≤ K := le_max_right _ _
    simpa only [mul_comm C K] using (div_le_iff₀ hC).mp h
  have hCK₃ : 1 ≤ C * K ^ (3 : ℕ) :=
    hCK.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hK1 (by decide)) hC.le)
  refine ⟨K, hK, ?_⟩
  intro P L hlines
  dsimp only
  by_cases hp : 0 < (P.card : ℝ)
  swap
  · have hP : P = ∅ := Finset.card_eq_zero.mp (by
      by_contra hn
      exact hp (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
    have hI : ((P.product L).filter fun x => x.1 ∈ x.2).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_of_forall_notMem
      intro z hz
      have hzP := (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
      exact Finset.notMem_empty z.1 (hP ▸ hzP)
    rw [hI, Nat.cast_zero]
    positivity
  have hline (ℓ : AffineSubspace ℝ Plane) (hℓ : ℓ ∈ L) :
      ∃ a b : Plane, ℓ = affineSpan ℝ ({a, b} : Set Plane) := by
    obtain ⟨a, b, _, he⟩ := hlines ℓ hℓ
    exact ⟨a, b, he⟩
  let G := planeIncidenceGraph P L
  let e := G.edgeFinset.card
  let r := (P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ)
  have hi : ((P.product L).filter fun x => x.1 ∈ x.2).card ≤ e + L.card :=
    affine_incidence_card_le_edge_card_add P L hline
  have hr : 0 ≤ r := by
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have he : (e : ℝ) ≤ K * (r + (P.card : ℝ)) := by
    by_cases hlarge : 4 * Fintype.card ↥P ≤ e
    · have hUpper : ((planeIncidenceDrawing P L hline).numCrossings : ℝ) ≤
          (L.card : ℝ) ^ 2 := by
        exact_mod_cast planeIncidenceDrawing_numCrossings_le P L hline
      have hquot : C * (e : ℝ) ^ 3 / (P.card : ℝ) ^ 2 ≤ (L.card : ℝ) ^ 2 :=
        (hcross P L hline hlarge).trans hUpper
      have hcubic := (div_le_iff₀ (pow_pos hp 2)).mp hquot
      have hscaled : ((e : ℝ) / K) ^ (3 : ℕ) ≤ (P.card : ℝ) ^ 2 * (L.card : ℝ) ^ 2 := by
        rw [div_pow]
        apply (div_le_iff₀ (pow_pos hK 3)).mpr
        calc
          (e : ℝ) ^ 3 ≤ (C * K ^ 3) * (e : ℝ) ^ 3 := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hCK₃
              (pow_nonneg (Nat.cast_nonneg e) 3)
          _ = C * (e : ℝ) ^ 3 * K ^ 3 := by ring
          _ ≤ ((L.card : ℝ) ^ 2 * (P.card : ℝ) ^ 2) * K ^ 3 :=
            mul_le_mul_of_nonneg_right hcubic (pow_nonneg hK.le 3)
          _ = (P.card : ℝ) ^ 2 * (L.card : ℝ) ^ 2 * K ^ 3 := by ring
      have hroot := edge_le_mul_rpow (div_nonneg (Nat.cast_nonneg e) hK.le)
        hp.le (Nat.cast_nonneg L.card) hscaled
      have heK : (e : ℝ) ≤ r * K := (div_le_iff₀ hK).mp hroot
      rw [mul_comm r K] at heK
      exact heK.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hp.le) hK.le)
    · simp only [Fintype.card_coe] at hlarge
      have hsmall : (e : ℝ) ≤ 4 * (P.card : ℝ) := by
        exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hlarge))
      exact hsmall.trans ((mul_le_mul_of_nonneg_right hK4 hp.le).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hr) hK.le))
  have hi' : (((P.product L).filter fun x => x.1 ∈ x.2).card : ℝ) ≤ (e : ℝ) + L.card := by
    exact_mod_cast hi
  change (((P.product L).filter fun x => x.1 ∈ x.2).card : ℝ) ≤ K * (r + P.card + L.card)
  calc
    _ ≤ (e : ℝ) + L.card := hi'
    _ ≤ K * (r + P.card) + K * (L.card : ℝ) := by
      simpa only [one_mul] using add_le_add he
        (mul_le_mul_of_nonneg_right hK1 (Nat.cast_nonneg L.card))
    _ = _ := by ring

/-- The planar edge bound for crossing-free edge subsets implies the incidence bound. -/
theorem szemerediTrotter_of_planar_edge_bound
    (hplanar : ∀ (P : Finset Plane) (L : Finset (AffineSubspace ℝ Plane))
        (hline : ∀ ℓ ∈ L, ∃ a b : Plane, ℓ = affineSpan ℝ ({a, b} : Set Plane))
        (t : Finset ↥P) (E : Finset (Sym2 ↥P)),
      E ⊆ (planeIncidenceGraph P L).edgeFinset →
      (∀ e ∈ E, e.toFinset ⊆ t) →
      (∀ x ∈ (planeIncidenceDrawing P L hline).crossings,
        CrossingDeletion.firstEdge x ∉ E ∨ CrossingDeletion.secondEdge x ∉ E) →
      E.card ≤ 3 * t.card) :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Finset Plane, ∀ L : Finset (AffineSubspace ℝ Plane),
        (∀ ℓ ∈ L, ∃ a b : Plane, a ≠ b ∧ ℓ = affineSpan ℝ ({a, b} : Set Plane)) →
        let I : ℕ := by
          classical
          exact ((P.product L).filter fun x => x.1 ∈ x.2).card
        (I : ℝ) ≤ C * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) +
          (P.card : ℝ) + (L.card : ℝ)) := by
  classical
  refine szemerediTrotter_of_incidence_crossing_inequality ⟨1 / 64, by norm_num, ?_⟩
  intro P L hline hdense
  have hc := CrossingDeletion.cubic_bound (planeIncidenceDrawing P L hline) (by
    rintro ⟨x, p, q, r, s⟩ hx
    simpa only [CrossingDeletion.firstEdge, CrossingDeletion.secondEdge, Sym2.toFinset_mk_eq]
      using planeIncidenceDrawing_crossing_disjoint hline hx) (hplanar P L hline) hdense
  rw [Fintype.card_coe] at hc
  refine le_trans (le_of_eq ?_) hc
  ring

theorem planeCoordinates_image_segment (u v : Plane) :
    planeCoordinates '' segment ℝ u v =
      segment ℝ (planeCoordinates u) (planeCoordinates v) := by
  let f : Plane →ₗ[ℝ] ℝ × ℝ :=
    { toFun := planeCoordinates
      map_add' := fun x y => by simp [planeCoordinates]
      map_smul' := fun c x => by simp [planeCoordinates] }
  exact image_segment ℝ f.toAffineMap u v

/-- The Szemerédi–Trotter incidence bound for points and lines in the plane. -/
theorem szemerediTrotter_plane :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Finset Plane, ∀ L : Finset (AffineSubspace ℝ Plane),
        (∀ ℓ ∈ L, ∃ a b : Plane, a ≠ b ∧ ℓ = affineSpan ℝ ({a, b} : Set Plane)) →
        let I : ℕ := by
          classical
          exact ((P.product L).filter fun x => x.1 ∈ x.2).card
        (I : ℝ) ≤ C * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) +
          (P.card : ℝ) + (L.card : ℝ)) := by
  refine szemerediTrotter_of_planar_edge_bound ?_
  intro P L hline t E hsub hends hfree
  refine PlanarSweep.straightLine_edge_bound (planeIncidenceDrawing P L hline) ?_ t E hsub hends hfree
  intro u v h
  change range (planeEdgePath (u : Plane) (v : Plane)) = segment ℝ (planeCoordinates u) (planeCoordinates v)
  rw [planeEdgePath_range, planeCoordinates_image_segment]

end IncidenceAlgebra


end

end

end MathlibExt.Geometry.SzemerediTrotter
