/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.WarsawCircle.Model

/-!
# The Warsaw circle as a plane subspace

Straighten the initial part of the angular chart without altering its sine graph.
Route the joining arc strictly below height $-1$ until it meets the bottom of the
limiting segment. All embeddings below have the subspace topology.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §1.3, Exercise 7, printed p. 79.
-/

public noncomputable section

open Set Real Function Topology ContinuousMap
namespace WarsawCircle

private def back (x : ℝ) := cutoff * (1 - x) / (1 - cutoff)
private def frame (x : ℝ) := (min x (back x), -(max (x - cutoff) 0) * (1 - x))
private lemma left_le_back (x : ℝ) : x ≤ back x ↔ x ≤ cutoff := by
  rw [back, le_div_iff₀ (sub_pos.mpr cutoff_lt_one)]; constructor <;> intro h <;> nlinarith
private lemma back_le_left (x : ℝ) : back x ≤ x ↔ cutoff ≤ x := by
  rw [back, div_le_iff₀ (sub_pos.mpr cutoff_lt_one)]; constructor <;> intro h <;> nlinarith
private lemma ends : frame 0 = frame 1 := by
  simp [frame, max_eq_right (neg_nonpos.mpr cutoff_pos.le), back,
    div_nonneg cutoff_pos.le (sub_pos.mpr cutoff_lt_one).le]

private def bend : C(UnitAddCircle, ℝ × ℝ) :=
  ⟨AddCircle.liftIoc 1 0 frame, AddCircle.liftIoc_zero_continuous ends (by
    apply Continuous.continuousOn; unfold frame back; fun_prop)⟩

/- The angular chart supplies the horizontal coordinate and an offset to the height. -/
def planar : C(Space, ℝ × ℝ) where
  toFun w := ((bend (projection w)).1, w.val.2 + (bend (projection w)).2)
  continuous_toFun := (bend.continuous.comp projection.continuous).fst.prodMk
    (continuous_subtype_val.snd.add (bend.continuous.comp projection.continuous).snd)

private lemma read_frame (t : Parameter) : bend (projection (param t)) = frame (angle t) :=
  AddCircle.liftIoc_zero_coe_apply (f := frame) (angle_mem t)

theorem planar_graph (t : Parameter) (h : t.val ≤ cutoff) :
    planar (param t) = (t.val, sin t.val⁻¹) := by
  change ((bend _).1, level t + (bend _).2) = _
  rw [read_frame, angle, min_eq_left (h.trans cutoff_lt_one.le), level_small _
    (h.trans cutoff_lt_one.le), height_eq h]
  simp [frame, min_eq_left ((left_le_back _).2 h), max_eq_right (sub_nonpos.mpr h)]

theorem planar_return (t : Parameter) (hc : cutoff ≤ t.val) (h : t.val ≤ 1) :
    planar (param t) = (cutoff * (1 - t.val) / (1 - cutoff),
      -1 - (t.val - cutoff) * (1 - t.val)) := by
  change ((bend _).1, level t + (bend _).2) = _
  rw [read_frame, angle, min_eq_left h, level_small _ h, height_tail hc]
  simp only [frame, min_eq_right ((back_le_left _).2 hc), max_eq_left (sub_nonneg.mpr hc)]
  exact Prod.ext rfl (by ring)

theorem planar_vertical (t : Parameter) (h : 1 ≤ t.val) :
    planar (param t) = (0, t.val - 2) := by
  change ((bend _).1, level t + (bend _).2) = _
  rw [read_frame, angle, min_eq_right h, level_large _ h]; simp [frame, back]

private lemma planar_pos (t : Parameter) : 0 < (planar (param t)).1 ↔ t.val < 1 := by
  rcases lt_or_ge t.val 1 with ht | ht
  · refine iff_of_true ?_ ht
    rcases le_total t.val cutoff with h | h
    · rw [planar_graph t h]; exact t.2.1
    · rw [planar_return t h ht.le]; exact div_pos (mul_pos cutoff_pos (sub_pos.mpr ht))
        (sub_pos.mpr cutoff_lt_one)
  · rw [planar_vertical t ht]; simp [not_lt.mpr ht]
private lemma below (t : Parameter) (ht : t.val < 1) :
    (planar (param t)).2 < -1 ↔ cutoff < t.val := by
  rcases lt_or_ge cutoff t.val with h | h
  · refine iff_of_true ?_ h; rw [planar_return t h.le ht.le]; dsimp
    linarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr ht)]
  · rw [planar_graph t h]; exact iff_of_false (not_lt.mpr (neg_one_le_sin _)) (not_lt.mpr h)

private lemma plane_one_to_one : Injective planar := by
  intro w w' e; obtain ⟨t, rfl⟩ := param_surjective w; obtain ⟨u, rfl⟩ := param_surjective w'
  have x := congrArg Prod.fst e; have y := congrArg Prod.snd e
  apply congrArg param; apply Subtype.ext
  by_cases ht : t.val < 1
  · have hu := (planar_pos u).1 (x ▸ (planar_pos t).2 ht)
    by_cases hc : cutoff < t.val
    · have hd := (below u hu).1 (y ▸ (below t ht).2 hc)
      rw [planar_return t hc.le ht.le, planar_return u hd.le hu.le] at x
      dsimp at x; have h := (div_left_inj₀ (sub_ne_zero.mpr cutoff_lt_one.ne')).mp x
      nlinarith [cutoff_pos, mul_left_cancel₀ cutoff_pos.ne' h]
    · have hd : ¬ cutoff < u.val := fun hh => hc ((below t ht).1 (y ▸ (below u hu).2 hh))
      rw [planar_graph t (le_of_not_gt hc), planar_graph u (le_of_not_gt hd)] at x; exact x
  · have hu : ¬ u.val < 1 := fun hh => ht ((planar_pos t).1 (x ▸ (planar_pos u).2 hh))
    rw [planar_vertical t (le_of_not_gt ht), planar_vertical u (le_of_not_gt hu)] at y
    exact sub_left_injective y

/-- **The cylinder model of the Warsaw circle embeds as a closed plane quasi-circle.**
The formulas of `planar_graph`, `planar_return`, and `planar_vertical` place the
oscillating arc, its return, and the limiting vertical segment in the plane. Together
these coordinates give a closed embedding; the union has its usual subspace topology.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 7, p. 79, for the planar quasi-circle. The explicit joining arc and
comparison with the angular model are derived here. -/
theorem isClosedEmbedding_planar : IsClosedEmbedding planar := by
  let : CompactSpace Space := compact_quotient.1
  exact planar.continuous.isClosedEmbedding plane_one_to_one

/-- **The plane image is the sine graph, the joining arc, and the limiting interval.**
Write $c=2/(3\pi)$. The plane image of the Warsaw circle is exactly the union of three
sets: $(t,\sin(1/t))$ for $0<t\le c$; $(c(1-t)/(1-c),-1-(t-c)(1-t))$ for $c\le t\le1$;
and $\{0\}\times[-1,1]$.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 7, p. 79, for the quasi-circle with a joining arc. The specific Cartesian
formula for that arc is derived here. -/
theorem planar_range : range planar =
    (fun t : ℝ => (t, sin t⁻¹)) '' Ioc 0 cutoff ∪
    (fun t : ℝ => (cutoff * (1 - t) / (1 - cutoff), -1 - (t - cutoff) * (1 - t))) ''
      Icc cutoff 1 ∪ ({0} ×ˢ Icc (-1) 1) := by
  ext p; constructor
  · rintro ⟨w, rfl⟩; obtain ⟨t, rfl⟩ := param_surjective w
    rcases le_total t.val cutoff with h | h
    · exact Or.inl (Or.inl ⟨t.val, ⟨t.2.1, h⟩, (planar_graph t h).symm⟩)
    rcases le_total t.val 1 with ht | ht
    · exact Or.inl (Or.inr ⟨t.val, ⟨h, ht⟩, (planar_return t h ht).symm⟩)
    · right; rw [planar_vertical t ht]; exact ⟨rfl, by constructor <;> linarith [t.2.2]⟩
  · rintro ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨hx, hy⟩)
    · let s : Parameter := ⟨t, ht.1, ht.2.trans (by linarith [cutoff_lt_one])⟩
      exact ⟨param s, planar_graph s ht.2⟩
    · let s : Parameter := ⟨t, cutoff_pos.trans_le ht.1, ht.2.trans (by norm_num)⟩
      exact ⟨param s, planar_return s ht.1 ht.2⟩
    · let s : Parameter := ⟨p.2 + 2, by constructor <;> linarith [hy.1, hy.2]⟩
      refine ⟨param s, (planar_vertical s (by dsimp [s]; linarith [hy.1])).trans ?_⟩
      exact Prod.ext (show p.1 = 0 from hx).symm (add_sub_cancel_right ..)

end WarsawCircle
