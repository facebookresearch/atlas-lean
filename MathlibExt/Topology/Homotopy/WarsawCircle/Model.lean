/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Counterexamples.TopologistsSineCurve
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.Contractible

/-!
# The Warsaw circle in a cylinder

Use turns modulo one for the angular coordinate in a cylinder. On $(0,c]$ the height
is $\sin(1/x)$, with $1/c=3\pi/2$. A horizontal arc at height $-1$ returns to the
seam. The limiting vertical interval occupies that seam. In particular the return
arc attaches to the bottom endpoint, not to an interior point of the interval.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §1.3, Exercise 7, printed p. 79.
-/

public noncomputable section

open Set Real Function Topology
open scoped unitInterval

namespace WarsawCircle

abbrev Parameter := Ioc (0 : ℝ) 3

/- Width of the oscillating part of one turn. -/
def cutoff : ℝ := (3 * π / 2)⁻¹
lemma cutoff_pos : 0 < cutoff := by unfold cutoff; positivity
lemma cutoff_lt_one : cutoff < 1 := by
  apply (inv_lt_one₀ (by positivity : 0 < 3 * π / 2)).2; linarith [pi_gt_three]

def height (x : ℝ) := sin (min x cutoff)⁻¹
lemma height_eq {x : ℝ} (h : x ≤ cutoff) : height x = sin x⁻¹ := by simp [height, h]
lemma height_tail {x : ℝ} (h : cutoff ≤ x) : height x = -1 := by
  rw [height, min_eq_right h, cutoff, inv_inv, show 3 * π / 2 = π + π / 2 by ring]
  simp [sin_add]
lemma continuousAt_height {x : ℝ} (hx : 0 < x) : ContinuousAt height x :=
  continuous_sin.continuousAt.comp ((continuousAt_id.min continuousAt_const).inv₀
    (ne_of_gt (lt_min hx cutoff_pos)))

/- Unwrapped angle and height, including the portion along the seam. -/
@[expose] def angle (t : Parameter) : ℝ := min t.val 1
def level (t : Parameter) : ℝ := height t.val + max (t.val - 1) 0
lemma continuous_angle : Continuous angle := continuous_subtype_val.min continuous_const
lemma continuous_level : Continuous level :=
  (continuous_iff_continuousAt.mpr fun x => (continuousAt_height x.2.1).comp
    continuous_subtype_val.continuousAt).add ((continuous_subtype_val.sub continuous_const).max
    continuous_const)
lemma angle_mem (t : Parameter) : angle t ∈ Ioc 0 1 :=
  ⟨lt_min t.2.1 zero_lt_one, min_le_right ..⟩
lemma level_small (t : Parameter) (h : t.val ≤ 1) : level t = height t.val := by
  simp [level, max_eq_right (sub_nonpos.mpr h)]
lemma level_large (t : Parameter) (h : 1 ≤ t.val) : level t = t.val - 2 := by
  rw [level, height_tail (cutoff_lt_one.le.trans h), max_eq_left (sub_nonneg.mpr h)]; ring
lemma level_mem (t : Parameter) : level t ∈ Icc (-1) 1 := by
  rcases le_total t.val 1 with h | h
  · rw [level_small t h]; exact sin_mem_Icc _
  · rw [level_large t h]; constructor <;> linarith [t.2.2]

@[expose] def raw : C(Parameter, UnitAddCircle × ℝ) where
  toFun t := ((angle t : UnitAddCircle), level t)
  continuous_toFun := (QuotientAddGroup.continuous_mk.comp continuous_angle).prodMk continuous_level

/-- **The Warsaw circle consists of an oscillating arc, a return arc, and its limiting segment.**
In a cylinder with angular coordinate in $\mathbb R/\mathbb Z$, take the graph of
$\sin(1/x)$ for $0<x\le c=2/(3\pi)$, then the horizontal return arc of height $-1$
through angle $1$. At angle zero include the whole vertical interval $[-1,1]$. Give
the union its subspace topology, not the topology of an interval parametrizing it.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 7, p. 79, for the quasi-circle with a joining arc. The cylinder coordinates
and choice of cutoff are specified here. -/
abbrev Space := ↥(range raw)

@[expose] def param : C(Parameter, Space) := ⟨fun t => ⟨raw t, mem_range_self _⟩,
  raw.continuous.subtype_mk _⟩
@[expose] def projection : C(Space, UnitAddCircle) := ⟨fun w => w.val.1, continuous_subtype_val.fst⟩
lemma param_surjective : Surjective param := by rintro ⟨_, t, rfl⟩; exact ⟨t, rfl⟩
private lemma angle_unique {x y : ℝ} (hx : x ∈ Ioc 0 1) (hy : y ∈ Ioc 0 1)
    (e : (x : UnitAddCircle) = y) : x = y :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ioc (a := 0) (by simpa using hx) (by simpa using hy)).mp e
lemma parameter_formula (t : Parameter) : angle t + level t - height (angle t) = t.val := by
  rcases le_total t.val 1 with h | h
  · simp [angle, level_small t h, min_eq_left h]
  · rw [angle, min_eq_right h, level_large t h, height_tail cutoff_lt_one.le]; ring

theorem param_injective : Injective param := by
  intro t u e; have v := congrArg (fun w : Space => w.val) e
  have a := angle_unique (angle_mem t) (angle_mem u) (congrArg Prod.fst v)
  have b : level t = level u := congrArg Prod.snd v
  apply Subtype.ext; rw [← parameter_formula t, ← parameter_formula u, a, b]

private def flat (y : Icc (-1 : ℝ) 1) : Parameter :=
  ⟨2 + y.val, by constructor <;> linarith [y.2.1, y.2.2]⟩
private lemma flat_ge (y : Icc (-1 : ℝ) 1) : 1 ≤ (flat y).val := by
  dsimp [flat]; linarith [y.2.1]
private lemma raw_flat (y : Icc (-1 : ℝ) 1) : raw (flat y) = (0, y.val) := by
  apply Prod.ext
  · change ((min _ 1 : ℝ) : UnitAddCircle) = 0; rw [min_eq_right (flat_ge y), AddCircle.coe_period]
  · change level _ = _; rw [level_large _ (flat_ge y)]; dsimp [flat]; ring

theorem seam_iff (y : ℝ) : ((0 : UnitAddCircle), y) ∈ range raw ↔ y ∈ Icc (-1) 1 := by
  constructor
  · rintro ⟨t, e⟩; rw [← show level t = y from congrArg Prod.snd e]; exact level_mem t
  · intro h; exact ⟨flat ⟨y, h⟩, raw_flat _⟩

lemma height_of_angle {x y : ℝ} (hx : x ∈ Ioo 0 1) (h : ((x : UnitAddCircle), y) ∈ range raw) :
    y = height x := by
  obtain ⟨t, ht⟩ := h
  have e := angle_unique (angle_mem t) ⟨hx.1, hx.2.le⟩ (congrArg Prod.fst ht)
  have a : t.val ≤ 1 := by by_contra! hh; rw [angle, min_eq_right hh.le] at e; linarith [hx.2]
  rw [angle, min_eq_left a] at e
  exact (congrArg Prod.snd ht : level t = y).symm.trans
    ((level_small t a).trans (congrArg height e))

/-- **Projection from the Warsaw circle collapses exactly the vertical interval.**
Angular projection onto the circle of turns is onto. Two distinct points with the
same angle must both lie on the vertical interval at zero; conversely that entire
interval is sent to zero. No points at distinct angles are identified.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 7, p. 79, for the collapse of the limiting segment. -/
theorem collapse_fibers : Surjective projection ∧
    (∀ a b, projection a = projection b → projection a ≠ 0 → a = b) ∧
    ∀ y : ℝ, ((0 : UnitAddCircle), y) ∈ range raw ↔ y ∈ Icc (-1) 1 := by
  constructor
  · intro q; let x := AddCircle.equivIoc (1 : ℝ) 0 q
    let t : Parameter := ⟨x.val, x.2.1, by linarith [x.2.2]⟩
    exact ⟨param t, by change ((min x.val 1 : ℝ) : UnitAddCircle) = q
                       rw [min_eq_left (by simpa using x.2.2)]; exact AddCircle.coe_equivIoc⟩
  · refine ⟨?_, seam_iff⟩; rintro ⟨_, t, rfl⟩ ⟨_, u, rfl⟩ e hn
    have h := angle_unique (angle_mem t) (angle_mem u) e
    have lt : angle t < 1 := lt_of_le_of_ne (angle_mem t).2 (fun k => hn
      ((congrArg (fun x : ℝ => (x : UnitAddCircle)) k).trans (AddCircle.coe_period 1)))
    apply Subtype.ext; apply Prod.ext e
    have v := height_of_angle ⟨(angle_mem u).1, h ▸ lt⟩ (mem_range_self u)
    exact (height_of_angle ⟨(angle_mem t).1, lt⟩ (mem_range_self t)).trans
      ((congrArg height h).trans v.symm)

private def boundedSine := TopologistsSineCurve.T ∩
  (Icc (0 : ℝ) cutoff ×ˢ Icc (-1 : ℝ) 1)
private def wrap : C(ℝ × ℝ, UnitAddCircle × ℝ) :=
  ⟨fun p => ((p.1 : UnitAddCircle), p.2),
    (QuotientAddGroup.continuous_mk.comp continuous_fst).prodMk
    continuous_snd⟩
private def tailParam : C(Icc cutoff 3, Parameter) :=
  ⟨fun u => ⟨u.val, cutoff_pos.trans_le u.2.1, u.2.2⟩, continuous_subtype_val.subtype_mk _⟩

private lemma decomposition : range raw = wrap '' boundedSine ∪ range (raw.comp tailParam) := by
  ext z; constructor
  · rintro ⟨t, rfl⟩; by_cases h : cutoff ≤ t.val
    · exact Or.inr ⟨⟨t.val, h, t.2.2⟩, rfl⟩
    · have hc := le_of_lt (lt_of_not_ge h)
      have ho := hc.trans cutoff_lt_one.le
      have eq : level t = sin t.val⁻¹ := (level_small t ho).trans (height_eq hc)
      refine Or.inl ⟨(t.val, level t), ⟨Or.inl ⟨t.val, t.2.1, Prod.ext rfl eq.symm⟩,
        ⟨t.2.1.le, hc⟩, level_mem t⟩, ?_⟩
      refine Prod.ext ?_ rfl
      change (t.val : UnitAddCircle) = ((min t.val 1 : ℝ) : UnitAddCircle); rw [min_eq_left ho]
  · rintro (⟨⟨x,y⟩, ⟨hz, ⟨hx,hy⟩⟩, rfl⟩ | ⟨t, rfl⟩)
    · rcases hz with ⟨u, hu, e⟩ | ⟨v, hv, e⟩
      · obtain rfl : u = x := congrArg Prod.fst e
        let t : Parameter := ⟨u, hu, by linarith [hx.2, cutoff_lt_one]⟩
        refine ⟨t, Prod.ext ?_ ?_⟩
        · change ((min u 1 : ℝ) : UnitAddCircle) = u; rw [min_eq_left (hx.2.trans cutoff_lt_one.le)]
        · exact ((level_small t (hx.2.trans cutoff_lt_one.le)).trans (height_eq hx.2)).trans
            (congrArg Prod.snd e)
      · obtain rfl : (0 : ℝ) = x := congrArg Prod.fst e
        exact (seam_iff y).2 hy
    · exact mem_range_self (tailParam t)

/-- **The Warsaw circle is compact and its angular projection is a quotient map.**
The Warsaw circle in the cylinder, consisting of the oscillating graph, return arc and
limiting vertical segment, is compact. Its angular projection gives the circle exactly
the quotient topology. Its fibers are described by `collapse_fibers`.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 7, p. 79, for the quotient map. The compactness verification for this
coordinate model is derived here. -/
theorem compact_quotient : CompactSpace Space ∧ IsQuotientMap projection := by
  have hs : IsCompact boundedSine := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (TopologistsSineCurve.isClosed_T.inter (isClosed_Icc.prod isClosed_Icc)) inter_subset_right
  have h : IsCompact (range raw) := decomposition ▸
    (hs.image wrap.continuous).union (isCompact_range (raw.comp tailParam).continuous)
  let : CompactSpace Space := isCompact_iff_compactSpace.mp h
  exact ⟨inferInstance, IsQuotientMap.of_surjective_continuous collapse_fibers.1
    projection.continuous⟩

end WarsawCircle
