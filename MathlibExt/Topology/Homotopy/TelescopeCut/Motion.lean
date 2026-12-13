/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.TelescopeCut.Slide
import Mathlib.Tactic

/-!
# Forward-closed cuts at finite distance from every vertex
-/

@[expose] public noncomputable section
open ContinuousMap
open scoped unitInterval
namespace Topology.StripDiagram
variable {ι : Type*} {D : StripDiagram ι}

structure Cut (D : StripDiagram ι) where
  depth : ι → ℕ
  active (i) : depth i ≠ 0 → D.active i
  decreases (i) : depth i ≠ 0 → depth (D.next i) < depth i
  closed (i) : depth i = 0 → depth (D.next i) = 0

namespace Cut
variable (c : Cut D)

-- A cut contains whole strips, not just the discrete set of their endpoints.
def kept : Set D.Telescope :=
  {z | (∃ i, c.depth i = 0 ∧ ∃ x, D.vertex i x = z) ∨
    (∃ i, c.depth i = 0 ∧ ∃ h t x, D.strip i h (t, x) = z)}

private abbrev stationary {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] (f : C(X, Z)) :=
  f.comp (ContinuousMap.snd : C(I × X, X))

private def advance (i) (h : D.active i) (b : C(I × D.space (D.next i), D.Telescope))
    (hb : ∀ x, b (0, x) = D.vertex (D.next i) x) : C(I × I × D.space i, D.Telescope) :=
  slide (D.strip i h) (b.comp ((ContinuousMap.id I).prodMap (D.bond i h)))
    (fun x => (D.strip_one i h x).trans (hb _).symm)

private def track (i : ι) : {v : C(I × D.space i, D.Telescope) // ∀ x, v (0, x) = D.vertex i x} :=
  if he : c.depth i = 0 then ⟨stationary (D.vertex i), fun _ => rfl⟩ else
    let b := track (D.next i)
    let h := c.active i he
    let a := advance i h b.val b.property
    ⟨a.comp ((ContinuousMap.id I).prodMap ((ContinuousMap.const _ 0).prodMk (.id _))), by
      intro x; exact (slide_zero ..).trans (D.strip_zero i h x)⟩
termination_by c.depth i
decreasing_by exact c.decreases i he

private def film (i) (h : D.active i) : C(I × I × D.space i, D.Telescope) :=
  if c.depth i = 0 then stationary (D.strip i h) else
    advance i h (c.track (D.next i)).val (c.track (D.next i)).property

private lemma film_start (i) (h : D.active i) (t x) :
    c.film i h (t, 0, x) = (c.track i).val (t, x) := by
  unfold film
  conv_rhs => rw [track]
  split_ifs with he
  · exact D.strip_zero i h x
  · rfl

private lemma film_end (i) (h : D.active i) (t x) :
    c.film i h (t, 1, x) = (c.track (D.next i)).val (t, D.bond i h x) := by
  unfold film; split_ifs with he
  · rw [track, dite_eq_left (c.closed i he)]; exact D.strip_one i h x
  · exact slide_top ..

/-- **Forward sliding is continuous without a uniform bound on the number of strips.**
Assign each vertex a nonnegative integer depth. Every vertex of positive depth has an outgoing
strip to a vertex of strictly smaller depth. The specified successor of every depth-zero vertex
also has depth zero, even when that vertex has no outgoing strip. Moving each point forward
gives a continuous family, stationary on the vertices and strips of depth zero. There need not
be one bound on all depths.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 1, printed p. 320, for the two linear telescope deformations. The depth-indexed
construction is derived here. -/
@[no_expose] def motion : C(I × D.Telescope, D.Telescope) :=
  D.paramDesc (fun i => (c.track i).val) c.film c.film_start c.film_end

lemma motion_initial (z : D.Telescope) : c.motion (0, z) = z := by
  apply D.induction (P := fun z => c.motion (0, z) = z) _ _ z
  · intro i x; exact (c.track i).property x
  · intro i h u x; change c.film i h (0, u, x) = _
    unfold film; split_ifs <;> first | rfl | exact slide_zero ..

lemma motion_fixed (z : D.Telescope) (hz : z ∈ c.kept) (t : I) : c.motion (t, z) = z := by
  rcases hz with ⟨i, he, x, rfl⟩ | ⟨i, he, h, u, x, rfl⟩
  · change (c.track i).val (t, x) = _; rw [track, dite_eq_left he]; rfl
  · change c.film i h (t, u, x) = _; rw [film, ite_eq_left he]; rfl

lemma final_vertex_step (i) (h : c.depth i ≠ 0) (x : D.space i) :
    c.motion (1, D.vertex i x) = c.motion (1, D.vertex (D.next i) (D.bond i (c.active i h) x)) := by
  change (c.track i).val (1, x) = _
  conv_lhs => rw [track, dite_eq_right h]
  change advance i _ _ _ (1, 0, x) = _
  exact slide_one ..

lemma final_strip_step (i) (h : D.active i) (hi : c.depth i ≠ 0) (u : I) (x : D.space i) :
    c.motion (1, D.strip i h (u, x)) = c.motion (1, D.vertex (D.next i) (D.bond i h x)) := by
  change c.film i h (1, u, x) = _
  rw [film, ite_eq_right hi]; exact slide_one ..

end Cut
end Topology.StripDiagram
