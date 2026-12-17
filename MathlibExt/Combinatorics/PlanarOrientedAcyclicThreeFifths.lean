/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Logic.Relation
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A planar oriented graph with no acyclic five-set

Start with a directed triangle and apply the digirth-three construction twice. The result
has seven vertices. Its five designated directed triangles cannot all be hit by two vertices.
Straight-line planarity is certified by integer determinants on the thirteen edges.

## Reference

* K. Knauer, P. Valicov and P. S. Wenger, *Planar digraphs without large acyclic sets*,
  J. Graph Theory 85 (2017), no. 1, 288–291, doi:10.1002/jgt.22061, §2, Theorem 1.
  Preprint: https://arxiv.org/abs/1504.06726v2.
-/

namespace MathlibExt.Combinatorics.PlanarOrientedAcyclicThreeFifthsWanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OPG-52197`), CC BY 4.0. -/

/-- An oriented graph is loopless and never contains both orientations of one edge. Mathlib's
`Digraph` is relation-valued, so parallel arcs are absent. -/
@[expose] public def IsOriented {V : Type} (D : Digraph V) : Prop :=
  (∀ v : V, ¬ D.Adj v v) ∧
    ∀ u v : V, D.Adj u v → ¬ D.Adj v u

/-- The directed relation induced on a finite vertex subset. -/
@[expose] public def inducedRelation {V : Type} (D : Digraph V) (S : Finset V)
    (u v : V) : Prop :=
  u ∈ S ∧ v ∈ S ∧ D.Adj u v

/-- A finite vertex subset is acyclic when its induced directed relation has no nonempty closed
 directed walk, expressed as irreflexivity of transitive closure. -/
@[expose] public def IsAcyclicInduced {V : Type} (D : Digraph V) (S : Finset V) : Prop :=
  ∀ v : V, ¬ Relation.TransGen (inducedRelation D S) v v

/-- Every finite planar oriented graph admits an acyclic induced subdigraph on at least three
fifths of its vertices, that is `|S| ≥ 3 |V| / 5` with the exact rational fraction. It is stated
cross-multiplied, as `3 * |V| ≤ 5 * |S|` over the naturals, which is not the same as comparing
`|S|` with the truncated natural-number quotient `(3 * |V|) / 5`. -/
@[expose] public def conjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V),
    IsOriented D → SimpleGraph.IsPlanar D.toSimpleGraphInclusive →
      ∃ S : Finset V, IsAcyclicInduced D S ∧ 3 * Fintype.card V ≤ 5 * S.card

private abbrev Pt := ℤ × ℤ
private def realPt (a : Pt) : ℝ × ℝ := (a.1, a.2)

-- Determinant of the displacement vectors b-a and d-c.
private def det (a b c d : Pt) : ℤ :=
  (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)

-- If the two supporting lines intersect on both segments, both affine parameters
-- must be endpoints. Multiplying by D² avoids a sign convention on edge directions.
private abbrev Certified (a b c d : Pt) : Prop :=
  let D := det a b c d
  let T := det a c c d
  let U := det a c a b
  D ≠ 0 ∧ (0 ≤ T * D ∧ T * D ≤ D ^ 2 → 0 ≤ U * D ∧ U * D ≤ D ^ 2 →
    (T = 0 ∨ T = D) ∧ (U = 0 ∨ U = D))

private theorem param_bounds {t : ℝ} {D T : ℤ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : t * D = T) : 0 ≤ T * D ∧ T * D ≤ D ^ 2 := by
  have hh : (T : ℝ) * D = t * (D : ℝ) ^ 2 := by rw [← h]; ring
  have lo : (0 : ℝ) ≤ (T : ℝ) * D := hh ▸ mul_nonneg ht (sq_nonneg _)
  have hi : (T : ℝ) * D ≤ (D : ℝ) ^ 2 := by
    rw [hh]
    exact mul_le_of_le_one_left (sq_nonneg _) ht'
  exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩

private theorem endpoint_param {t : ℝ} {D T : ℤ} (hd : D ≠ 0) (h : t * D = T)
    (he : T = 0 ∨ T = D) : t = 0 ∨ t = 1 := by
  have hn : (D : ℝ) ≠ 0 := by exact_mod_cast hd
  rcases he with hz | hd'
  · left
    exact (mul_eq_zero.mp (by simpa [hz] using h)).resolve_right hn
  · right
    exact mul_right_cancel₀ hn (by simpa [hd'] using h : t * (D : ℝ) = 1 * D)

private theorem endpoint_mem {a b p : ℝ × ℝ} {t : ℝ}
    (hx : p.1 = a.1 + t * (b.1 - a.1)) (hy : p.2 = a.2 + t * (b.2 - a.2))
    (he : t = 0 ∨ t = 1) : p ∈ ({a, b} : Set (ℝ × ℝ)) := by
  rcases he with rfl | rfl
  · exact Or.inl (Prod.ext (by simpa using hx) (by simpa using hy))
  · exact Or.inr (Prod.ext (by simpa using hx) (by simpa using hy))

private theorem intersection {a b c d : Pt} (ok : Certified a b c d) :
    SimpleGraph.Segment (realPt a) (realPt b) ∩ SimpleGraph.Segment (realPt c) (realPt d) ⊆
      ({realPt a, realPt b} : Set (ℝ × ℝ)) ∩ {realPt c, realPt d} := by
  rintro p ⟨⟨t, ht, ht', hx, hy⟩, ⟨s, hs, hs', kx, ky⟩⟩
  have ex := hx.symm.trans kx
  have ey := hy.symm.trans ky
  dsimp only [realPt] at ex ey
  have hT : t * (det a b c d : ℝ) = det a c c d := by
    simp only [det, Int.cast_sub, Int.cast_mul]
    linear_combination ((d.2 : ℝ) - c.2) * ex - ((d.1 : ℝ) - c.1) * ey
  have hU : s * (det a b c d : ℝ) = det a c a b := by
    simp only [det, Int.cast_sub, Int.cast_mul]
    linear_combination ((b.2 : ℝ) - a.2) * ex - ((b.1 : ℝ) - a.1) * ey
  obtain ⟨he, he'⟩ := ok.2 (param_bounds ht ht' hT) (param_bounds hs hs' hU)
  exact ⟨endpoint_mem hx hy (endpoint_param ok.1 hT he),
    endpoint_mem kx ky (endpoint_param ok.1 hU he')⟩

private abbrev V := Fin 7

private def outgoing : V → Finset V := ![{1, 3}, {2, 3}, {0}, {4, 5}, {0, 1, 5}, {6}, {3, 4}]

private def witness : Digraph V := ⟨fun i j => j ∈ outgoing i⟩

private instance : DecidableRel witness.Adj := fun i j =>
  inferInstanceAs (Decidable (j ∈ outgoing i))

private def loc : V → Pt := ![(-12, 0), (12, 0), (0, 24), (0, 12), (0, 4), (-4, 6), (-2, 7)]

private abbrev edge (i j : V) : Prop := j ∈ outgoing i ∨ i ∈ outgoing j

private theorem drawing_check : ∀ i j k l : V, edge i j → edge k l →
    ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) → Certified (loc i) (loc j) (loc k) (loc l) := by
  decide +kernel

private theorem witness_planar : SimpleGraph.IsPlanar witness.toSimpleGraphInclusive := by
  have hi : Function.Injective loc := by
    change ∀ ⦃i j : V⦄, loc i = loc j → i = j
    decide
  have hcoords : Function.Injective realPt := by
    intro a b e
    have hx := congrArg Prod.fst e
    have hy := congrArg Prod.snd e
    change (a.1 : ℝ) = b.1 at hx
    change (a.2 : ℝ) = b.2 at hy
    apply Prod.ext
    · exact_mod_cast hx
    · exact_mod_cast hy
  let f := realPt ∘ loc
  have hf : Function.Injective f := hcoords.comp hi
  refine Or.inr ⟨f, hf, fun {_ _} h => hf.ne h.ne, ?_⟩
  intro i j k l h₁ h₂ hn
  have hne : ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hn rfl
    · exact hn (Set.pair_comm _ _)
  exact intersection (drawing_check i j k l h₁.2 h₂.2 hne)

-- A full directed triangle inside `S` gives a positive-length closed walk in its induced relation.
private theorem triangle_obstruction {S : Finset V} {a b c : V} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hab : witness.Adj a b) (hbc : witness.Adj b c) (hca : witness.Adj c a) :
    ¬ IsAcyclicInduced witness S := by
  intro hs
  apply hs a
  exact ((Relation.TransGen.single (r := inducedRelation witness S) ⟨ha, hb, hab⟩).tail
    ⟨hb, hc, hbc⟩).tail ⟨hc, ha, hca⟩

-- At least one of 012, 034, 134, 356 and 456 survives any two vertex deletions.
private theorem five_contains_triangle : ∀ S : Finset V, 5 ≤ S.card →
    ({0, 1, 2} : Finset V) ⊆ S ∨ ({0, 3, 4} : Finset V) ⊆ S ∨
      ({1, 3, 4} : Finset V) ⊆ S ∨ ({3, 5, 6} : Finset V) ⊆ S ∨
        ({4, 5, 6} : Finset V) ⊆ S := by decide +kernel

private theorem upper (S : Finset V) (hs : IsAcyclicInduced witness S) : S.card ≤ 4 := by
  by_contra! h
  rcases five_contains_triangle S h with h | h | h | h | h <;>
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at h <;>
    exact triangle_obstruction h.1 h.2.1 h.2.2 (by decide) (by decide) (by decide) hs

private def four : Finset V := {0, 1, 3, 5}

private theorem four_acyclic : IsAcyclicInduced witness four := by
  have steps : ∀ a b : V, a ∈ four → b ∈ four → b ∈ outgoing a → a < b := by decide
  have increasing {a b} (h : Relation.TransGen (inducedRelation witness four) a b) : a < b := by
    induction h with
    | single h => exact steps _ _ h.1 h.2.1 h.2.2
    | tail _ h ih => exact ih.trans (steps _ _ h.1 h.2.1 h.2.2)
  exact fun v h => lt_irrefl v (increasing h)

private theorem seven_vertex_example : ∃ D : Digraph V, IsOriented D ∧
    SimpleGraph.IsPlanar D.toSimpleGraphInclusive ∧ (∀ S, IsAcyclicInduced D S → S.card ≤ 4) ∧
    ∃ S, IsAcyclicInduced D S ∧ S.card = 4 := by
  have hor : IsOriented witness := by
    unfold IsOriented witness
    decide
  exact ⟨witness, hor, witness_planar, upper, four, four_acyclic, by decide⟩

/--
Harutyunyan's 3n/5 conjecture fails: the seven-vertex instance of Knauer, Valicov, and Wenger's
construction is an oriented planar graph whose largest acyclic induced subset has four vertices,
and 5 · 4 < 3 · 7. Source: Kolja Knauer, Petru Valicov, and Paul S. Wenger, Planar digraphs
without large acyclic sets, J. Graph Theory 85 (2017), no. 1, 288–291, doi:10.1002/jgt.22061,
Theorem 1; preprint arXiv:1504.06726v2 (2016), https://arxiv.org/abs/1504.06726v2. Moved from
`OpenConjectures/Combinatorics/PlanarOrientedAcyclicThreeFifths`.
-/
public theorem conjecture_refuted : ¬ conjecture := by
  intro h
  obtain ⟨D, hor, hp, hub, _⟩ := seven_vertex_example
  obtain ⟨S, hS, hlarge⟩ := h V D hor hp
  have hsmall := hub S hS
  rw [Fintype.card_fin] at hlarge
  omega

end MathlibExt.Combinatorics.PlanarOrientedAcyclicThreeFifthsWanted
