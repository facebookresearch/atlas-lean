/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Connected.PolygonalDetours.Generic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic

/-!
# Two straight segments of nearly shortest total length
-/

public noncomputable section
open Set Metric Module
namespace Topology.PolygonalDetours

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : ι → AffineSubspace ℝ E} [Countable ι]

omit [FiniteDimensional ℝ E] [Countable ι] in
/-- **The two-segment path stays in the domain minus the flats.** For a convex $\Omega$, endpoints
$x,y\in\Omega\cap P$ and a bend $z\in\Omega$ in `bends P F`, the path along $[x,z]$ and $[z,y]$
lies in $\Omega\setminus\bigcup_i F_i$. -/
lemma path_range {x y z : E} {Ω P : Set E} (hΩ : Convex ℝ Ω) (hx : x ∈ Ω ∩ P)
    (hy : y ∈ Ω ∩ P) (hz : z ∈ Ω ∩ bends P F) :
    range ((Path.segment x z).trans (Path.segment z y)) ⊆ Ω \ ⋃ i, (F i : Set E) := by
  rw [Path.trans_range, Path.range_segment, Path.range_segment, segment_symm ℝ z y]
  have segment_ok (w : E) (hw : w ∈ Ω ∩ P) : segment ℝ w z ⊆ Ω \ ⋃ i, (F i : Set E) := by
    intro p hp; refine ⟨hΩ.segment_subset hw.1 hz.1 hp, ?_⟩
    intro h; obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact disjoint_left.mp ((mem_bends.mp hz.2).2 _ hw.2 i) hp hi
  exact union_subset (segment_ok _ hx) (segment_ok _ hy)

/-- **An almost shortest two-segment detour stays in the given open convex domain.**
In a finite-dimensional real normed space remove countably many affine flats of codimension at
least two. Fix two surviving points $x,y$ of an open convex domain. For every $\varepsilon>0$
there is a bend $z$ in that domain, within $\varepsilon/2$ of the midpoint, for which the path
$x,z,y$ avoids all flats and has sum of segment lengths less than $d(x,y)+\varepsilon$.
The same bend sees every member of any prescribed countable set of surviving endpoints by an
unobstructed segment. Only the endpoints in the convex domain are promised segments inside it.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §14, Problems 14.24x–14.25x, printed
p. 80. -/
theorem short_detour (F : ι → AffineSubspace ℝ E) {P Ω : Set E} (small : P.Countable)
    (gap : ∀ i, finrank ℝ (F i).direction + 2 ≤ finrank ℝ E) (safe : ∀ p ∈ P, ∀ i, p ∉ F i)
    (op : IsOpen Ω) (conv : Convex ℝ Ω) {x y : E} (hx : x ∈ Ω \ ⋃ i, (F i : Set E))
    (hy : y ∈ Ω \ ⋃ i, (F i : Set E)) {ε : ℝ} (pos : 0 < ε) :
    ∃ z ∈ Ω ∩ bends P F, dist z (midpoint ℝ x y) < ε / 2 ∧
      dist x z + dist z y < dist x y + ε ∧
      range ((Path.segment x z).trans (Path.segment z y)) ⊆ Ω \ ⋃ i, (F i : Set E) := by
  let Q := insert x (insert y P)
  have qs : Q.Countable := (small.insert y).insert x
  have qsafe : ∀ p ∈ Q, ∀ i, p ∉ F i := by
    rintro p (rfl | rfl | hp) i
    · exact fun h => hx.2 (mem_iUnion.mpr ⟨i, h⟩)
    · exact fun h => hy.2 (mem_iUnion.mpr ⟨i, h⟩)
    · exact safe _ hp i
  let m := midpoint ℝ x y
  have hm : m ∈ Ω := conv.midpoint_mem hx.1 hy.1
  obtain ⟨z, ok, hz⟩ := (generic_bends F qs gap qsafe).1.exists_mem_open
    (op.inter (isOpen_ball (x := m) (ε := ε / 2))) ⟨m, hm, mem_ball_self (half_pos pos)⟩
  have zΩ : z ∈ Ω := hz.1
  have zm : dist z m < ε / 2 := hz.2
  have good := mem_bends.mp ok
  refine ⟨z, ⟨zΩ, mem_bends.mpr ⟨good.1, fun w hw => good.2 w (by simp [Q, hw])⟩⟩, zm, ?_, ?_⟩
  · have h1 := dist_triangle x m z; have h2 := dist_triangle z m y
    rw [dist_comm m z] at h1
    have a : dist x m = dist x y / 2 := by
      rw [show m = midpoint ℝ x y by rfl, dist_left_midpoint]; norm_num; ring
    have b : dist m y = dist x y / 2 := by
      rw [show m = midpoint ℝ x y by rfl, dist_midpoint_right]; norm_num; ring
    linarith
  · exact path_range conv ⟨hx.1, by simp [Q]⟩ ⟨hy.1, by simp [Q]⟩ ⟨zΩ, ok⟩

end Topology.PolygonalDetours
