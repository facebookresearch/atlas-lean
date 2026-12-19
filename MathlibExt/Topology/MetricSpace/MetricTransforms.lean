/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Distance transforms and three-point tests

Distinct points of a metric space give positive triangle sides. Conversely, every positive
triple satisfying all three weak triangle inequalities is realized by a metric on three points,
including triples with equality. Consequently three-point metrics detect all obstructions to
transforming distances by a scalar function. No compatibility of the old and new topologies
is required.
-/

public section

open Set

namespace Metric

/-- **Preservation of all metrics on a given type by a distance transform.**
For a real function $F$ and a type $X$, this means that for each metric $d$ on $X$ there is
a metric on $X$ whose distance from $x$ to $y$ is $F(d(x,y))$. There is no restriction on
$F$ at negative arguments, and the two metrics need not induce the same topology.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §7.1, Exercise 7.1.5, p. 262,
https://www.jirka.org/ra/, poses a sufficient condition for composing distances. The predicate
quantifying over metrics is defined here. -/
@[expose] def PreservesMetricsOn (F : ℝ → ℝ) (X : Type*) : Prop :=
  ∀ d : MetricSpace X, ∃ m : MetricSpace X, ∀ x y : X, m.dist x y = F (d.dist x y)

private abbrev TriangleTest (F : ℝ → ℝ) : Prop := ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
    a ≤ b + c → b ≤ a + c → c ≤ a + b → F a ≤ F b + F c

private theorem of_triangle_test {F : ℝ → ℝ} (h₀ : F 0 = 0) (hp : ∀ r > 0, 0 < F r)
    (ht : TriangleTest F) (X : Type*) : PreservesMetricsOn F X := by
  intro d
  let _ := d
  let m : MetricSpace X := {
    dist := fun x y ↦ F (dist x y)
    dist_self := fun x ↦ by rw [dist_self, h₀]
    dist_comm := fun x y ↦ by rw [dist_comm x y]
    dist_triangle := by
      intro x y z
      by_cases hxy : x = y
      · subst y; simp [h₀]
      by_cases hyz : y = z
      · subst z; simp [h₀]
      by_cases hxz : x = z
      · subst z
        simp only [dist_self, h₀]
        exact add_nonneg (hp _ (dist_pos.mpr hxy)).le (hp _ (dist_pos.mpr (Ne.symm hxy))).le
      have h := dist_triangle_left y z x
      exact ht _ _ _ (dist_pos.mpr hxz) (dist_pos.mpr hxy) (dist_pos.mpr hyz)
        (dist_triangle _ _ _) (dist_triangle_right _ _ _) (by simpa [add_comm] using h)
    eq_of_dist_eq_zero := by
      intro x y he
      by_contra hne
      exact (hp _ (dist_pos.mpr hne)).ne' he }
  exact ⟨m, fun _ _ ↦ rfl⟩

private def lengths (a b c : ℝ) (i j : Fin 3) : ℝ :=
  if i = j then 0 else if i = 1 ∨ j = 1 then (if i = 0 ∨ j = 0 then b else c) else a

private noncomputable abbrev threePoints {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha' : a ≤ b + c) (hb' : b ≤ a + c) (hc' : c ≤ a + b) : MetricSpace (Fin 3) where
  dist := lengths a b c
  dist_self i := by fin_cases i <;> rfl
  dist_comm i j := by fin_cases i <;> fin_cases j <;> rfl
  dist_triangle i j k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [lengths, Fin.isValue] <;> linarith
  eq_of_dist_eq_zero := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first | rfl | (exfalso; norm_num [lengths, Fin.isValue] at h; linarith)

private theorem sides_from_metrics {F : ℝ → ℝ} (h : PreservesMetricsOn F (Fin 3)) :
    F 0 = 0 ∧ (∀ r > 0, 0 < F r) ∧ TriangleTest F := by
  constructor
  · let d := threePoints (a := 1) (b := 1) (c := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨m, he⟩ := h d
    exact (he 0 0).symm.trans (m.dist_self 0)
  constructor
  · intro r hr
    let d := threePoints hr hr hr (by linarith) (by linarith) (by linarith)
    obtain ⟨m, he⟩ := h d
    have hpos : 0 < m.dist 0 2 := @dist_pos (Fin 3) m 0 2 |>.mpr (by decide)
    exact (he 0 2) ▸ hpos
  · intro a b c ha hb hc ha' hb' hc'
    obtain ⟨m, he⟩ := h (threePoints ha hb hc ha' hb' hc')
    have hm := m.dist_triangle 0 1 2
    rwa [he, he, he] at hm

/-- **The three-point criterion for a scalar distance transform.**
A real function $F$ preserves every metric on a three-point set exactly under these conditions:
$F(0)=0$, $F(r)>0$ for every $r>0$, and whenever $a,b,c>0$ satisfy all three triangle
inequalities, $F(a)\le F(b)+F(c)$. The test includes triples with a side equal to the sum
of the other two. Permuting the variables tests each transformed side.

Source: The positive-triple characterization is proved here. Jiří Lebl, *Basic Analysis I*,
v6.3, §7.1, Exercise 7.1.5, p. 262, https://www.jirka.org/ra/, poses a sufficient condition
under monotonicity and subadditivity, not this characterization. -/
theorem preservesMetricsOn_fin_three_iff (F : ℝ → ℝ) : PreservesMetricsOn F (Fin 3) ↔
    F 0 = 0 ∧ (∀ r > 0, 0 < F r) ∧ ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      a ≤ b + c → b ≤ a + c → c ≤ a + b → F a ≤ F b + F c :=
  ⟨sides_from_metrics, fun ⟨h₀, hp, ht⟩ ↦ of_triangle_test h₀ hp ht _⟩

/-- **Three-point metric tests suffice for spaces of any cardinality.**
If $F$ takes the distances of every metric on three points to the distances of another metric
on those points, then it does so for every metric on any type $X$.

Source: Proved here from the triangle-side criterion. The related sufficient condition is posed
in Jiří Lebl, *Basic Analysis I*, v6.3, §7.1, Exercise 7.1.5, p. 262, https://www.jirka.org/ra/. -/
theorem PreservesMetricsOn.of_fin_three {F : ℝ → ℝ} (h : PreservesMetricsOn F (Fin 3))
    (X : Type*) : PreservesMetricsOn F X := by
  obtain ⟨h₀, hp, ht⟩ := (preservesMetricsOn_fin_three_iff F).mp h
  exact of_triangle_test h₀ hp ht X

/-- **Nondecreasing subadditive transforms of a metric.**
Let $F$ be nonnegative and nondecreasing on $[0,\infty)$, with zero as its only zero there
and $F(0)=0$. If $F(s+t)\le F(s)+F(t)$ for nonnegative $s,t$, then every metric $d$
on $X$ yields a metric on $X$ with distance $(x,y)\mapsto F(d(x,y))$.

Source: Posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, §7.1,
Exercise 7.1.5, p. 262, https://www.jirka.org/ra/. -/
theorem preservesMetricsOn_of_monotone_subadditive {F : NNReal → ℝ} (hm : Monotone F)
    (hn : ∀ t, 0 ≤ F t) (hz : ∀ t, F t = 0 ↔ t = 0) (hs : ∀ s t, F (s + t) ≤ F s + F t)
    (X : Type*) : PreservesMetricsOn (fun r ↦ F r.toNNReal) X := by
  apply of_triangle_test (by simpa using (hz 0).mpr rfl)
  · intro r hr
    exact lt_of_le_of_ne (hn _) (fun he ↦ (Real.toNNReal_pos.mpr hr).ne' ((hz _).mp he.symm))
  · intro a b c _ hb hc hab _ _
    have h := hm (Real.toNNReal_le_toNNReal hab)
    rw [Real.toNNReal_add hb.le hc.le] at h
    exact h.trans (hs _ _)

end Metric
