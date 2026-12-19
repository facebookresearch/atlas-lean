/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Interval constraints on distances between two spaces

Keep the distances inside each space fixed and specify bands on any nonempty family of
pairs across the two spaces. Two inequalities per ordered pair of bands suffice. The
first propagates lower bounds from upper bounds, and the second prevents a shortcut
through the opposite space. The greatest extension uses just one crossing at a time.
-/

@[expose] public section

namespace MathlibExt.Geometry

variable {X Y I : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The four-point inequalities for the unknown cross-distances of a pseudometric on
`X ⊕ Y` that restricts to the given distances. The first controls changes of both
endpoints and the second bounds distortion by the two crossing costs. -/
def IsCrossDistance (F : X → Y → ℝ) : Prop :=
  ∀ x z y w, F x y ≤ F z w + dist x z + dist y w ∧
    |dist x z - dist y w| ≤ F x y + F z w

/-- The cross-distance inequalities are equivalent to realization by a pseudometric
on the disjoint union with the two prescribed restrictions. -/
theorem isCrossDistance_iff_pseudoMetric (F : X → Y → ℝ) :
    IsCrossDistance F ↔ ∃ M : PseudoMetricSpace (X ⊕ Y),
      (∀ x z : X, @dist _ M.toDist (.inl x) (.inl z) = dist x z) ∧
      (∀ y w : Y, @dist _ M.toDist (.inr y) (.inr w) = dist y w) ∧
      ∀ x y, @dist _ M.toDist (.inl x) (.inr y) = F x y := by
  constructor
  · intro h
    let D : X ⊕ Y → X ⊕ Y → ℝ := Sum.elim (fun x => Sum.elim (dist x) (F x))
      (fun y => Sum.elim (fun x => F x y) (dist y))
    have tri : ∀ a b c, D a c ≤ D a b + D b c := by
      rintro (x | u) (z | v) (t | w) <;> simp only [D, Sum.elim_inl, Sum.elim_inr]
      · exact dist_triangle _ _ _
      · linarith only [(h x z w w).1, dist_self w]
      · linarith only [(abs_sub_le_iff.mp (h x t v v).2).1, dist_self v]
      · linarith only [(h x x w v).1, dist_self x, dist_comm w v]
      · linarith only [(h t z u u).1, dist_self u, dist_comm t z]
      · linarith only [(abs_sub_le_iff.mp (h z z u w).2).2, dist_self z]
      · linarith only [(h t t u v).1, dist_self t]
      · exact dist_triangle _ _ _
    let M : PseudoMetricSpace (X ⊕ Y) :=
      { dist := D
        dist_self := by rintro (x | y) <;> exact dist_self _
        dist_comm := by rintro (x | y) (z | w) <;> first | rfl | exact dist_comm _ _
        dist_triangle := tri }
    exact ⟨M, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro ⟨M, hx, hy, hf⟩ x z y w
    have rev (v : Y) (u : X) : dist (Sum.inr v) (Sum.inl u) = F u v :=
      (dist_comm _ _).trans (hf u v)
    have ht := dist_triangle4 (Sum.inl x) (Sum.inl z) (Sum.inr w) (Sum.inr y)
    have hl := dist_triangle4 (Sum.inl x) (Sum.inr y) (Sum.inr w) (Sum.inl z)
    have hr := dist_triangle4 (Sum.inr y) (Sum.inl x) (Sum.inl z) (Sum.inr w)
    rw [hf, hx, hf, hy, dist_comm w y] at ht
    rw [hx, hf, hy, rev] at hl
    rw [hy, rev, hx, hf] at hr
    rw [abs_sub_le_iff]
    exact ⟨by linarith only [ht], by linarith only [hl], by linarith only [hr]⟩

private theorem necessary {a : I → X} {b : I → Y} {L U : I → ℝ} {F : X → Y → ℝ}
    (hf : IsCrossDistance F) (h : ∀ i, L i ≤ F (a i) (b i) ∧ F (a i) (b i) ≤ U i) (i j : I) :
    L i ≤ U j + dist (a i) (a j) + dist (b i) (b j) ∧
    |dist (a i) (a j) - dist (b i) (b j)| ≤ U i + U j := by
  have e := hf (a i) (a j) (b i) (b j)
  exact ⟨by linarith only [e.1, (h i).1, (h j).2], e.2.trans (add_le_add (h i).2 (h j).2)⟩

/-- For a nonempty family of paired sites, the infimum of the one-crossing costs is
the greatest cross-distance satisfying all bands exactly when the ordered pairs of
bands satisfy the propagation and distortion tests. Sites may repeat on either side;
neither boundedness of the spaces nor attainment of any infimum is assumed. -/
theorem isGreatest_crossDistance_iff [Nonempty I] (a : I → X) (b : I → Y) (L U : I → ℝ) :
    IsGreatest {F : X → Y → ℝ | IsCrossDistance F ∧
      ∀ i, L i ≤ F (a i) (b i) ∧ F (a i) (b i) ≤ U i}
      (fun x y => sInf (Set.range fun i => U i + dist x (a i) + dist y (b i))) ↔
    ∀ i j, L i ≤ U j + dist (a i) (a j) + dist (b i) (b j) ∧
      |dist (a i) (a j) - dist (b i) (b j)| ≤ U i + U j := by
  constructor
  · intro h
    exact necessary h.1.1 h.1.2
  intro h
  let C (x : X) (y : Y) (i : I) := U i + dist x (a i) + dist y (b i)
  let F (x : X) (y : Y) := sInf (Set.range (C x y))
  have le (x : X) (y : Y) (i : I) : F x y ≤ C x y i := by
    refine csInf_le ⟨0, ?_⟩ ⟨i, rfl⟩
    rintro _ ⟨j, rfl⟩
    have hu : 0 ≤ U j := by
      have e := (h j j).2
      simp only [dist_self, sub_zero, abs_zero] at e
      linarith only [e]
    exact add_nonneg (add_nonneg hu dist_nonneg) dist_nonneg
  have lower (x : X) (y : Y) (r : ℝ) (hr : ∀ i, r ≤ C x y i) : r ≤ F x y := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨i, rfl⟩
    exact hr i
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x z y w
    change F x y ≤ F z w + dist x z + dist y w ∧ |dist x z - dist y w| ≤ F x y + F z w
    constructor
    · apply sub_le_iff_le_add.mp
      apply sub_le_iff_le_add.mp
      apply lower
      intro i
      have e := le x y i
      unfold C at e ⊢
      linarith only [e, dist_triangle x z (a i), dist_triangle y w (b i)]
    · apply sub_le_iff_le_add.mp
      apply lower
      intro i
      rw [sub_le_iff_le_add, add_comm (C x y i)]
      apply sub_le_iff_le_add.mp
      apply lower
      intro j
      have e := abs_sub_le_iff.mp (h i j).2
      unfold C
      rw [sub_le_iff_le_add, abs_sub_le_iff]
      constructor
      · linarith only [e.1, dist_triangle4 x (a i) (a j) z, dist_triangle4 (b i) y w (b j),
          dist_comm (a j) z, dist_comm (b i) y]
      · linarith only [e.2, dist_triangle4 y (b i) (b j) w, dist_triangle4 (a i) x z (a j),
          dist_comm (b j) w, dist_comm (a i) x]
  · intro i
    exact ⟨lower (a i) (b i) (L i) (fun j => (h i j).1),
      by simpa only [C, dist_self, add_zero] using le (a i) (b i) i⟩
  · rintro G ⟨hg, hb⟩ x y
    apply lower
    intro i
    unfold C
    linarith only [(hg x (a i) y (b i)).1, (hb i).2]

/-- Test an exact additional cross-distance `r` using only the original interval data.
The first conjunct tests the original family, the second rules out a negative distance,
and the last compares the new pair with each old pair. This also covers empty data. -/
theorem exists_crossDistance_at_iff (a : I → X) (b : I → Y) (L U : I → ℝ)
    (x : X) (y : Y) (r : ℝ) :
    (∃ F : X → Y → ℝ, IsCrossDistance F ∧ (∀ i, L i ≤ F (a i) (b i) ∧ F (a i) (b i) ≤ U i) ∧
      F x y = r) ↔
    (∀ i j, L i ≤ U j + dist (a i) (a j) + dist (b i) (b j) ∧
      |dist (a i) (a j) - dist (b i) (b j)| ≤ U i + U j) ∧ 0 ≤ r ∧
    ∀ i, L i ≤ r + dist x (a i) + dist y (b i) ∧ r ≤ U i + dist x (a i) + dist y (b i) ∧
      |dist x (a i) - dist y (b i)| ≤ r + U i := by
  constructor
  · rintro ⟨F, hf, hb, rfl⟩
    refine ⟨necessary hf hb, ?_, ?_⟩
    · have e := (hf x x y y).2
      simp only [dist_self, sub_zero, abs_zero] at e
      linarith only [e]
    intro i
    have e := hf x (a i) y (b i)
    have g := (hf (a i) x (b i) y).1
    rw [dist_comm (a i), dist_comm (b i)] at g
    exact ⟨(hb i).1.trans g, by linarith only [e.1, (hb i).2],
      by linarith only [e.2, (hb i).2]⟩
  · rintro ⟨old, hr, h⟩
    have best := (isGreatest_crossDistance_iff (fun i : Option I => i.elim x a)
      (fun i => i.elim y b) (fun i => i.elim r L) (fun i => i.elim r U)).2 (by
        rintro (_ | i) (_ | j) <;> simp only [Option.elim_none, Option.elim_some]
        · simp [hr]
        · exact ⟨(h j).2.1, (h j).2.2⟩
        · rw [dist_comm (a i) x, dist_comm (b i) y, add_comm (U i) r]
          exact ⟨(h i).1, (h i).2.2⟩
        · exact old i j)
    exact ⟨_, best.1.1, fun i => best.1.2 (some i),
      le_antisymm (best.1.2 none).2 (best.1.2 none).1⟩

end MathlibExt.Geometry
