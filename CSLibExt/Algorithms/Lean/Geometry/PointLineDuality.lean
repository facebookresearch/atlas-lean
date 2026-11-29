/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.LineArrangement
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Point–line duality

A point `(a, b)` represents the line `y = a*x - b`. Conversely the line `y = s*x + t`
represents the point `(s, -t)`. The two planes have the same coordinates, but a point and
its dual have different types: a dual line is an affine subspace, not a pair of coefficients.
Vertical lines are excluded; horizontal lines are not.

## Reference

Dan Halperin and Micha Sharir, *Arrangements*, §28.7, “Example: Minimum Area Triangle”,
p. 746 of the July 28, 2017 preliminary version for the third edition of the *Handbook of
Discrete and Computational Geometry*. The incidence, order, and intersection statements below
are consequences of the transform given there.
-/

public section

namespace Cslib.Algorithms.Lean.Geometry

/-- An affine line is nonvertical when it contains two points with different abscissae. -/
abbrev NonverticalLine :=
  {L : AffineLine // ∃ p ∈ L.val, ∃ q ∈ L.val, p.1 ≠ q.1}

namespace NonverticalLine

private theorem finrank_line {p q : ℝ × ℝ} (h : p ≠ q) :
    Module.finrank ℝ line[ℝ, p, q].direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair_rev]
  exact finrank_span_singleton (vsub_ne_zero.mpr h.symm)

/-- The affine graph of `x ↦ s*x + t`, spanned by its points at abscissae zero and one. -/
noncomputable def graph (s t : ℝ) : NonverticalLine :=
  let p : ℝ × ℝ := (0, t)
  let q : ℝ × ℝ := (1, s + t)
  have hx : p.1 ≠ q.1 := zero_ne_one
  have hp := left_mem_affineSpan_pair ℝ p q
  have hq := right_mem_affineSpan_pair ℝ p q
  ⟨⟨line[ℝ, p, q], ⟨p, hp⟩, finrank_line (fun h ↦ hx (congrArg Prod.fst h))⟩,
    p, hp, q, hq, hx⟩

/-- Membership in the affine graph is exactly the slope–intercept equation. -/
@[simp] theorem mem_graph (s t : ℝ) (p : ℝ × ℝ) :
    p ∈ (graph s t).val.val ↔ p.2 = s * p.1 + t := by
  change p ∈ line[ℝ, ((0, t) : ℝ × ℝ), (1, s + t)] ↔ _
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  have eval (r : ℝ) : AffineMap.lineMap ((0, t) : ℝ × ℝ) (1, s + t) r = (r, s * r + t) := by
    ext <;> simp [AffineMap.lineMap_apply_module', mul_comm]
  simp_rw [eval]
  exact ⟨fun ⟨_, eq⟩ ↦ eq ▸ rfl, fun h ↦ ⟨p.1, Prod.ext rfl h.symm⟩⟩

private theorem span_eq_line {L : AffineLine} {p q : ℝ × ℝ}
    (hp : p ∈ L.val) (hq : q ∈ L.val) (hne : p ≠ q) : line[ℝ, p, q] = L.val := by
  have hle := affineSpan_pair_le_of_mem_of_mem hp hq (k := ℝ)
  let : FiniteDimensional ℝ L.val.direction := .of_finrank_eq_succ L.property.2
  apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le _
    ⟨p, left_mem_affineSpan_pair ℝ p q⟩ hle
  exact Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    ((finrank_line hne).trans L.property.2.symm)

/-- Points with different abscissae determine a unique nonvertical line. Its underlying affine
subspace is the span of the two points. -/
theorem existsUnique_join (p q : ℝ × ℝ) (hx : p.1 ≠ q.1) :
    ∃! L : NonverticalLine, p ∈ L.val.val ∧ q ∈ L.val.val := by
  have hne : p ≠ q := fun e ↦ hx (congrArg Prod.fst e)
  have hp := left_mem_affineSpan_pair ℝ p q
  have hq := right_mem_affineSpan_pair ℝ p q
  let L : NonverticalLine :=
    ⟨⟨line[ℝ, p, q], ⟨p, hp⟩, finrank_line hne⟩, p, hp, q, hq, hx⟩
  exact ⟨L, ⟨hp, hq⟩, fun _ ⟨hp', hq'⟩ ↦
    Subtype.ext (Subtype.ext (span_eq_line hp' hq' hne).symm)⟩

private theorem graph_surjective :
    Function.Surjective (fun p : ℝ × ℝ ↦ graph p.1 (-p.2)) := by
  intro L
  obtain ⟨p, hp, q, hq, hx⟩ := L.property
  let s := (q.2 - p.2) / (q.1 - p.1)
  let b := s * p.1 - p.2
  have h : s * (q.1 - p.1) = q.2 - p.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr hx.symm)
  refine ⟨(s, b), (existsUnique_join p q hx).unique ⟨?_, ?_⟩ ⟨hp, hq⟩⟩
  · apply (mem_graph ..).2
    dsimp [b]
    ring
  · apply (mem_graph ..).2
    dsimp [b]
    linarith only [h]

private theorem graph_injective :
    Function.Injective (fun p : ℝ × ℝ ↦ graph p.1 (-p.2)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ (h : graph a (-b) = graph c (-d))
  have he (x : ℝ) : a * x + -b = c * x + -d := by
    apply (mem_graph c (-d) (x, a * x + -b)).1
    rw [← h]
    exact (mem_graph ..).2 rfl
  have h₀ := he 0
  have h₁ := he 1
  exact Prod.ext (by linarith only [h₀, h₁]) (by linarith only [h₀])

end NonverticalLine

/-- **Point–line duality.** The point `(a,b)` is dual to the nonvertical affine line
`y = a*x - b`; the line `y = s*x + t` is dual to `(s,-t)`. The two assignments are inverse. -/
noncomputable def pointLineDuality : (ℝ × ℝ) ≃ NonverticalLine :=
  Equiv.ofBijective (fun p ↦ NonverticalLine.graph p.1 (-p.2))
    ⟨NonverticalLine.graph_injective, NonverticalLine.graph_surjective⟩

namespace PointLineDuality

open NonverticalLine

/-- The ordinate on the dual of `p` is `p.1*x - p.2`. -/
@[simp] theorem mem_dual (p q : ℝ × ℝ) :
    q ∈ (pointLineDuality p).val.val ↔ q.2 = p.1 * q.1 - p.2 := by
  change q ∈ (graph p.1 (-p.2)).val.val ↔ _
  simpa only [sub_eq_add_neg] using mem_graph p.1 (-p.2) q

/-- Reading an affine equation in the inverse direction negates its intercept. -/
@[simp] theorem dualPoint_graph (s t : ℝ) : pointLineDuality.symm (graph s t) = (s, -t) := by
  apply pointLineDuality.injective
  rw [Equiv.apply_symm_apply]
  change graph s t = graph s (- -t)
  rw [neg_neg]

/-- Incidence reverses the roles of points and lines. -/
theorem incidence (p : ℝ × ℝ) (L : NonverticalLine) :
    p ∈ L.val.val ↔ pointLineDuality.symm L ∈ (pointLineDuality p).val.val := by
  obtain ⟨q, rfl⟩ := pointLineDuality.surjective L
  rw [Equiv.symm_apply_apply, mem_dual, mem_dual]
  constructor <;> intro h <;> linarith only [h]

/-- Signed vertical displacement from a line at the point's abscissa: positive above,
negative below, and zero on the line. This is not perpendicular distance. -/
noncomputable def verticalResidual (p : ℝ × ℝ) (L : NonverticalLine) : ℝ :=
  p.2 - ((pointLineDuality.symm L).1 * p.1 - (pointLineDuality.symm L).2)

/-- On `y = s*x + t` the displacement subtracts the actual ordinate at `p.1`. -/
@[simp] theorem verticalResidual_graph (p : ℝ × ℝ) (s t : ℝ) :
    verticalResidual p (graph s t) = p.2 - (s * p.1 + t) := by
  simp [verticalResidual]

/-- Duality preserves the signed displacement itself, hence both strict vertical orders. -/
theorem verticalResidual_duality (p : ℝ × ℝ) (L : NonverticalLine) :
    verticalResidual p L = verticalResidual (pointLineDuality.symm L) (pointLineDuality p) := by
  simp only [verticalResidual, Equiv.symm_apply_apply]
  ring

private theorem graph_direction (s t : ℝ) :
    (graph s t).val.val.direction = Submodule.span ℝ {((1, s) : ℝ × ℝ)} := by
  change line[ℝ, ((0, t) : ℝ × ℝ), (1, s + t)].direction = _
  rw [direction_affineSpan, vectorSpan_pair_rev]
  congr 2
  ext <;> simp [vsub_eq_sub]

/-- Parallelism in the affine plane is equality of the abscissae of the dual points. -/
theorem parallel_iff (L M : NonverticalLine) :
    L.val.val.Parallel M.val.val ↔ (pointLineDuality.symm L).1 = (pointLineDuality.symm M).1 := by
  obtain ⟨p, rfl⟩ := pointLineDuality.surjective L
  obtain ⟨q, rfl⟩ := pointLineDuality.surjective M
  simp only [Equiv.symm_apply_apply]
  change (graph p.1 (-p.2)).val.val.Parallel (graph q.1 (-q.2)).val.val ↔ _
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot, graph_direction,
    graph_direction]
  have nb (N : NonverticalLine) : N.val.val ≠ ⊥ :=
    (AffineSubspace.nonempty_iff_ne_bot _).mp N.val.property.1
  simp only [nb, iff_self, and_true]
  constructor
  · intro h
    have hv := Submodule.mem_span_singleton_self (R := ℝ) ((1, p.1) : ℝ × ℝ)
    rw [h, Submodule.mem_span_singleton] at hv
    obtain ⟨r, hr⟩ := hv
    have hr₁ : r = 1 := by simpa using congrArg Prod.fst hr
    simpa [hr₁] using (congrArg Prod.snd hr).symm
  · intro h
    rw [h]

/-- Two nonparallel nonvertical affine lines have exactly one finite intersection. In the dual
plane this is uniqueness of the join of two points with different abscissae. -/
theorem existsUnique_intersection (L M : NonverticalLine) (h : ¬ L.val.val.Parallel M.val.val) :
    ∃! p : ℝ × ℝ, p ∈ L.val.val ∧ p ∈ M.val.val := by
  obtain ⟨J, ⟨hL, hM⟩, unique⟩ := existsUnique_join _ _ ((parallel_iff L M).not.mp h)
  refine ⟨pointLineDuality.symm J, ⟨(incidence ..).2 ?_, (incidence ..).2 ?_⟩, ?_⟩
  · simpa only [Equiv.apply_symm_apply] using hL
  · simpa only [Equiv.apply_symm_apply] using hM
  · rintro p ⟨hpL, hpM⟩
    exact pointLineDuality.eq_symm_apply.mpr
      (unique _ ⟨(incidence ..).1 hpL, (incidence ..).1 hpM⟩)

/-- An intersection dualizes to the actual affine span of both dual points. Nonparallelism
ensures the two points differ, so this span really is their joining line. -/
theorem intersection_iff_dual_eq_span (L M : NonverticalLine) (h : ¬ L.val.val.Parallel M.val.val)
    (p : ℝ × ℝ) : p ∈ L.val.val ∧ p ∈ M.val.val ↔
      (pointLineDuality p).val.val = line[ℝ, pointLineDuality.symm L, pointLineDuality.symm M] := by
  rw [incidence p L, incidence p M]
  constructor
  · rintro ⟨hp, hq⟩
    have hx := (parallel_iff L M).not.mp h
    exact (span_eq_line hp hq (fun e ↦ hx (congrArg Prod.fst e))).symm
  · intro e
    rw [e]
    exact ⟨left_mem_affineSpan_pair .., right_mem_affineSpan_pair ..⟩

end PointLineDuality

end Cslib.Algorithms.Lean.Geometry
