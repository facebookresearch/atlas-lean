/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.SphereCapRetraction
public import MathlibExt.Topology.Homotopy.Cofibration
import Mathlib.Tactic

/-! # Homotopy extension with finite marks and prescribed support -/
noncomputable section
open Set Metric Topology Function
open scoped unitInterval

namespace SphereTracks
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "S" => sphere (0 : E) 1
variable {W Y : Type*} [TopologicalSpace W] [TopologicalSpace Y]

private lemma one (a : S) {R : ℝ} (hr : 0 < R) (h1 : R ≤ 1) (f : C(W × S, Y))
    (h : C(I × W, Y)) (start : ∀ w, h (0, w) = f (w, a)) :
    ∃ F : C((I × W) × S, Y), (∀ w x, F ((0, w), x) = f (w, x)) ∧
      (∀ t w, F ((t, w), a) = h (t, w)) ∧ ∀ t w x, R ≤ dist x a → F ((t, w), x) = f (w, x) := by
  obtain ⟨g, bot, mark, either, off⟩ := cap a hr h1
  let read : C((I × W) × S, I × S) := g.comp ⟨fun p ↦ (p.1.1, p.2), by fun_prop⟩
  let bottom : C((I × W) × S, Y) := f.comp ⟨fun p ↦ (p.1.2, (read p).2), by fun_prop⟩
  let side : C((I × W) × S, Y) := h.comp ⟨fun p ↦ ((read p).1, p.1.2), by fun_prop⟩
  let d : C((I × W) × S, ℝ) := ⟨fun p ↦ dist (read p).2 a, by fun_prop⟩
  let t : C((I × W) × S, ℝ) := ⟨fun p ↦ ((read p).1 : ℝ), by fun_prop⟩
  have agree (p) (eq : d p = t p) : side p = bottom p := by
    change dist (g (p.1.1, p.2)).2 a = ((g (p.1.1, p.2)).1 : ℝ) at eq
    obtain ⟨ht, hx⟩ : (g (p.1.1, p.2)).1 = 0 ∧ (g (p.1.1, p.2)).2 = a := by
      rcases either (p.1.1, p.2) with ht | hx
      · rw [ht] at eq; exact ⟨ht, dist_eq_zero.mp eq⟩
      · rw [hx, dist_self] at eq; exact ⟨Subtype.ext eq.symm, hx⟩
    change h ((g (p.1.1, p.2)).1, p.1.2) = f (p.1.2, (g (p.1.1, p.2)).2)
    rw [ht, hx, start]
  -- In the retracted cylinder either time or distance to the mark vanishes. Comparing
  -- them selects the correct face, with both maps agreeing at their intersection.
  let F : C((I × W) × S, Y) := ⟨fun p ↦ if d p ≤ t p then side p else bottom p,
    side.continuous.if_le bottom.continuous d.continuous t.continuous agree⟩
  have readout (u w x) : F ((u, w), x) = if dist (g (u, x)).2 a ≤ ((g (u, x)).1 : ℝ)
      then h ((g (u, x)).1, w) else f (w, (g (u, x)).2) := rfl
  have zero (u w x) (eq : g (u, x) = (0, x)) : F ((u, w), x) = f (w, x) := by
    rw [readout, eq]; change (if dist x a ≤ 0 then h (0, w) else f (w, x)) = _; split_ifs with hh
    · have hx : x = a := dist_le_zero.mp hh; rw [hx, start]
    · rfl
  exact ⟨F, fun w x ↦ zero 0 w x (bot x), fun u w ↦ by rw [readout, mark]; simp [u.2.1],
    fun u w x hx ↦ zero u w x (off (u, x) hx)⟩

/-- **Extending finitely many sphere-point tracks inside any prescribed neighborhood.**
Let a finite set of points on the unit sphere of a real normed space lie in an open set.
For a continuously parametrized family of maps to any space, prescribe a continuous
track at each mark, jointly in time and the parameter and starting at the original
value. There is a jointly continuous family that realizes every track at its given time
and leaves every point outside the open set at its original value for all time.

Source: Derived here as a controlled extension of the fixed-point conclusion posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge
University Press, 2002; author's online edition, PDF dated 26 October 2022, §2.2, Exercise 6,
p. 155. -/
public theorem tracks (A : Set S) (ha : A.Finite) {U : Set S} (hu : IsOpen U) (inc : A ⊆ U)
    (f : C(W × S, Y)) (h : A → C(I × W, Y)) (start : ∀ a w, h a (0, w) = f (w, a.val)) :
    ∃ F : C((I × W) × S, Y), (∀ w x, F ((0, w), x) = f (w, x)) ∧
      (∀ t w a, F ((t, w), a.val) = h a (t, w)) ∧ ∀ t w x, x ∉ U → F ((t, w), x) = f (w, x) := by
  classical
  induction A, ha using Set.Finite.induction_on generalizing U with
  | empty =>
    exact ⟨f.comp ⟨fun p ↦ (p.1.2, p.2), by fun_prop⟩, fun _ _ ↦ rfl,
      fun _ _ a ↦ a.2.elim, fun _ _ _ _ ↦ rfl⟩
  | @insert a B hab fin ih =>
    -- Reserve one cap for the new point; the old deformation is stationary on its closure.
    obtain ⟨ε, he, ball_in⟩ := Metric.isOpen_iff.mp (hu.sdiff fin.isClosed) a
      ⟨inc (mem_insert a B), hab⟩
    let R := min 1 (ε / 2)
    have hr : 0 < R := lt_min one_pos (half_pos he)
    have small : R < ε := (min_le_right ..).trans_lt (half_lt_self he)
    have clear (b : B) : R < dist b.val a := by
      by_contra! hle; exact (ball_in (hle.trans_lt small)).2 b.2
    let V := U \ closedBall a R
    have vb : B ⊆ V := fun x hx ↦ ⟨inc (mem_insert_of_mem _ hx), not_le.mpr (clear ⟨x, hx⟩)⟩
    let old (b : B) : ↥(insert a B : Set S) := ⟨b.val, mem_insert_of_mem _ b.2⟩
    let newMark : ↥(insert a B : Set S) := ⟨a, mem_insert ..⟩
    obtain ⟨G, g0, gb, goff⟩ :=
      ih (hu.sdiff isClosed_closedBall) vb (fun b ↦ h (old b)) (fun b ↦ start (old b))
    obtain ⟨K, k0, ka, koff⟩ := one a hr (min_le_left ..) f (h newMark) (start newMark)
    let d : C((I × W) × S, ℝ) := ⟨fun p ↦ dist p.2 a, continuous_snd.dist continuous_const⟩
    let F : C((I × W) × S, Y) := ⟨fun p ↦ if d p ≤ R then K p else G p,
      K.continuous.if_le G.continuous d.continuous continuous_const (by
        rintro ⟨⟨t, w⟩, x⟩ eq; change dist x a = R at eq
        exact (koff t w x eq.ge).trans (goff t w x (fun hx ↦ hx.2
          (mem_closedBall.mpr eq.le))).symm)⟩
    have useF (t w x) : F ((t, w), x) = if dist x a ≤ R then K ((t, w), x) else G ((t, w), x) := rfl
    refine ⟨F, fun w x ↦ by rw [useF]; split_ifs <;> first | apply k0 | apply g0, ?_, ?_⟩
    · rintro t w ⟨x, hx⟩; rcases mem_insert_iff.mp hx with rfl | hB
      · rw [useF, dist_self, ite_eq_left hr.le]; exact ka t w
      · rw [useF, ite_eq_right (not_le.mpr (clear ⟨x, hB⟩))]; exact gb t w ⟨x, hB⟩
    · intro t w x hx; rw [useF, ite_eq_right (fun h ↦ hx (ball_in (h.trans_lt small)).1)]
      exact goff t w x (fun hv ↦ hx hv.1)

/-- **A finite set of marks on a normed sphere has the homotopy extension property.**
The inclusion of the finite marked subspace is a cofibration without finite-dimensionality
or connectedness assumptions.

Source: Derived here for the fixed-point homotopy posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press,
2002; author's online edition, PDF dated 26 October 2022, §2.2, Exercise 6, p. 155. -/
public theorem finite_hep (A : Set S) (hA : A.Finite) : A.HasHomotopyExtensionProperty := by
  intro Y _ f h h0
  let f' : C(Unit × S, Y) := f.comp .snd
  let k (a : A) : C(I × Unit, Y) := h.comp ⟨fun p ↦ (p.1, a), by fun_prop⟩
  obtain ⟨F, F0, Fa, _⟩ := tracks A hA isOpen_univ (subset_univ _) f' k (fun a _ ↦ h0 a)
  exact ⟨F.comp ⟨fun p ↦ ((p.1, ()), p.2), by fun_prop⟩, fun x ↦ F0 () x, fun t a ↦ Fa t () a⟩

end SphereTracks
end
