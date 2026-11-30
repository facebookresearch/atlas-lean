/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Sym2
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic.Ring

/-!
# Edges outside monochromatic triangles

For `n ≥ 7`, every two-colouring of the edges of the complete graph on `n` vertices leaves
at most `⌊n²/4⌋` edges in no monochromatic triangle. If the graph of such edges is triangle-free,
Mantel's theorem gives the bound. Otherwise the colour constraints around a triangle give a
vertex of uncovered degree at most three. Deleting it gives the inductive step from seven
vertices, where we verify the bound by a finite Boolean calculation.

## References

* Peter Keevash and Benny Sudakov, *On the number of edges not covered by monochromatic copies of a
  fixed graph*, Journal of Combinatorial Theory, Series B 90 (2004), 41–53, Theorem 1.1 (upper bound
  for `n ≥ 7`) and Section 2 (colour constraints), https://doi.org/10.1016/S0095-8956(03)00075-3.
* W. Mantel, *Problem 28*, Wiskundige Opgaven 10 (1907), 60–61. We use Mantel's bound through
  Mathlib's `SimpleGraph.CliqueFree.card_edgeFinset_le` and `SimpleGraph.turanNumber_two`.
-/

namespace MathlibExt.GraphTheory.MonochromaticTriangleUncoveredEdgesErdosProblem639Wanted

@[expose] public section

/-- In the red/blue colouring `c` of the edges of `K_n`, the edge `{x, y}` lies in a monochromatic
triangle. The test also admits `x = y`, where `s(x, x)` is no edge of `K_n`;
`uncoveredEdgesAtMostQuarter` applies it only to `x ≠ y`. -/
def InMonoTriangle {n : ℕ} (c : Sym2 (Fin n) → Fin 2) (x y : Fin n) : Prop :=
  ∃ z, z ≠ x ∧ z ≠ y ∧ c s(x, z) = c s(x, y) ∧ c s(y, z) = c s(x, y)

/-- Erdős Problem 639, for `n ≥ 7`: in every red/blue colouring of the edges of `K_n` at most
`⌊n²/4⌋` edges lie in no monochromatic triangle. -/
def uncoveredEdgesAtMostQuarter : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ c : Sym2 (Fin n) → Fin 2,
    {e : Sym2 (Fin n) | ∃ x y, x ≠ y ∧ e = s(x, y) ∧ ¬ InMonoTriangle c x y}.ncard ≤ n ^ 2 / 4

end

open SimpleGraph

private def uncoveredGraph {n : ℕ} (c : Sym2 (Fin n) → Fin 2) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ¬ InMonoTriangle c x y
  symm := ⟨fun x y ⟨hne, h⟩ => ⟨hne.symm, fun ⟨z, hzx, hzy, hx, hy⟩ =>
    h ⟨z, hzy, hzx, by rwa [Sym2.eq_swap (a := x) (b := y)],
      by rwa [Sym2.eq_swap (a := x) (b := y)]⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance {n : ℕ} (c : Sym2 (Fin n) → Fin 2) : DecidableRel (uncoveredGraph c).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ ¬ ∃ z : Fin n,
    z ≠ x ∧ z ≠ y ∧ c s(x, z) = c s(x, y) ∧ c s(y, z) = c s(x, y)))

private lemma card_uncoveredGraph {n : ℕ} (c : Sym2 (Fin n) → Fin 2) :
    (uncoveredGraph c).edgeFinset.card =
      {e : Sym2 (Fin n) | ∃ x y, x ≠ y ∧ e = s(x, y) ∧ ¬ InMonoTriangle c x y}.ncard := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset]
  congr 1
  ext e
  constructor
  · induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have hxy := (mem_edgeSet (G := uncoveredGraph c)).mp he
      exact ⟨x, y, hxy.1, rfl, hxy.2⟩
  · rintro ⟨x, y, hxy, rfl, h⟩
    exact (mem_edgeSet (G := uncoveredGraph c)).mpr ⟨hxy, h⟩

private lemma card_ordered_pairs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2).card =
      G.edgeFinset.card := by
  apply Finset.card_bij (fun p _ => s(p.1, p.2))
  · intro p hp
    exact mem_edgeFinset.mpr ((mem_edgeSet (G := G)).mpr (Finset.mem_filter.mp hp).2.2)
  · intro a ha b hb hab
    rcases Sym2.eq_iff.mp hab with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Prod.ext h₁ h₂
    · have ha' := (Finset.mem_filter.mp ha).2.1
      have hb' := (Finset.mem_filter.mp hb).2.1
      omega
  · intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have hxy := (mem_edgeSet (G := G)).mp (mem_edgeFinset.mp he)
      rcases lt_or_gt_of_ne hxy.ne with h | h
      · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hxy⟩, rfl⟩
      · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hxy.symm⟩, Sym2.eq_swap⟩

/-- **Cardinality of uncovered edges by increasing pairs.** In any two-colouring `c` of `K_n`,
the number of unordered edges with distinct endpoints that lie in no monochromatic triangle is
the number of pairs `x < y` for which no `z ≠ x, y` has both edges to `x` and `y` of the colour
of `{x, y}`. -/
public theorem ncard_uncovered_edges_eq_card_ordered_pairs {n : ℕ} (c : Sym2 (Fin n) → Fin 2) :
    {e : Sym2 (Fin n) | ∃ x y, x ≠ y ∧ e = s(x, y) ∧ ¬ InMonoTriangle c x y}.ncard =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧
        ¬ ∃ z, z ≠ p.1 ∧ z ≠ p.2 ∧ c s(p.1, z) = c s(p.1, p.2) ∧
          c s(p.2, z) = c s(p.1, p.2)).card := by
  have h :
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧
        ¬ ∃ z, z ≠ p.1 ∧ z ≠ p.2 ∧ c s(p.1, z) = c s(p.1, p.2) ∧
          c s(p.2, z) = c s(p.1, p.2)) =
      Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ (uncoveredGraph c).Adj p.1 p.2 := by
    apply Finset.ext
    intro p
    rw [Finset.mem_filter, Finset.mem_filter]
    exact ⟨fun ⟨hm, hlt, hn⟩ => ⟨hm, hlt, hlt.ne, hn⟩,
      fun ⟨hm, hlt, _, hn⟩ => ⟨hm, hlt, hn⟩⟩
  rw [h, card_ordered_pairs, card_uncoveredGraph]

/-- **Equivalent forms of the Erdős 639 bound.** The universal bound $\lfloor n^2/4 \rfloor$
on uncovered unordered edges for every $n \ge 7$ and every two-colouring of $K_n$ is equivalent
to the same universal bound on increasing pairs `x < y` for which no `z ≠ x, y` has both edges
to `x` and `y` of the colour of `{x, y}`. -/
public theorem uncoveredEdgesAtMostQuarter_iff : uncoveredEdgesAtMostQuarter ↔
    ∀ (n : ℕ), 7 ≤ n → ∀ c : Sym2 (Fin n) → Fin 2,
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧
        ¬ ∃ z, z ≠ p.1 ∧ z ≠ p.2 ∧ c s(p.1, z) = c s(p.1, p.2) ∧
          c s(p.2, z) = c s(p.1, p.2)).card ≤ n ^ 2 / 4 := by
  unfold uncoveredEdgesAtMostQuarter
  simp only [ncard_uncovered_edges_eq_card_ordered_pairs]

private lemma degree_le_card_of_neighbors {n : ℕ} {c : Sym2 (Fin n) → Fin 2} {x : Fin n}
    (s : Finset (Fin n)) (h : ∀ y, (uncoveredGraph c).Adj x y → y ∈ s) :
    (uncoveredGraph c).degree x ≤ s.card := by
  rw [← card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun y hy => h y ((mem_neighborFinset _ _ _).mp hy)

-- Every edge from the centre of a mixed uncovered triangle to the outside has the colour of yz.
private lemma outside_color {n : ℕ} {c : Sym2 (Fin n) → Fin 2} {x y z u : Fin n}
    (hxy : (uncoveredGraph c).Adj x y) (hxz : (uncoveredGraph c).Adj x z)
    (hyz : (uncoveredGraph c).Adj y z) (hcenter : c s(x, z) = c s(x, y))
    (hu : u ≠ x) (huy : u ≠ y) (huz : u ≠ z) : c s(x, u) = c s(y, z) := by
  have hcolors : c s(x, y) ≠ c s(y, z) := fun h =>
    hxy.2 ⟨z, hxz.ne.symm, hyz.ne.symm, hcenter, h.symm⟩
  by_contra! hxu
  have hred : c s(x, u) = c s(x, y) := by omega
  have hyu : c s(y, u) ≠ c s(x, y) := fun h => hxy.2 ⟨u, hu, huy, hred, h⟩
  have hzu : c s(z, u) ≠ c s(x, y) := fun h =>
    hxz.2 ⟨u, hu, huz, hred.trans hcenter.symm, h.trans hcenter.symm⟩
  exact hyz.2 ⟨u, huy, huz, by omega, by omega⟩

-- The triangle is oriented so that the two edges at x share a colour.
private lemma exists_degree_le_three_of_center {n : ℕ} (hn : 6 ≤ n)
    {c : Sym2 (Fin n) → Fin 2} {x y z : Fin n} (hxy : (uncoveredGraph c).Adj x y)
    (hxz : (uncoveredGraph c).Adj x z) (hyz : (uncoveredGraph c).Adj y z)
    (hcenter : c s(x, z) = c s(x, y)) : ∃ v, (uncoveredGraph c).degree v ≤ 3 := by
  have hcolors : c s(x, y) ≠ c s(y, z) := fun h =>
    hxy.2 ⟨z, hxz.ne.symm, hyz.ne.symm, hcenter, h.symm⟩
  have hx (u : Fin n) (hu : u ≠ x) (huy : u ≠ y) (huz : u ≠ z) :
      c s(x, u) = c s(y, z) := outside_color hxy hxz hyz hcenter hu huy huz
  by_cases hw : ∃ w, w ≠ y ∧ w ≠ z ∧ (uncoveredGraph c).Adj x w
  · obtain ⟨w, hwy, hwz, hxw⟩ := hw
    let s : Finset (Fin n) := {x, y, z, w}
    have hs : s.card ≤ 4 := by
      dsimp [s]
      simp [hxy.ne, hxz.ne, hyz.ne, hxw.ne, hwy.symm, hwz.symm]
    have hx' (u : Fin n) (hu : u ∉ s) : c s(x, u) = c s(y, z) := by
      simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      exact hx u hu.1 hu.2.1 hu.2.2.1
    -- An uncovered edge xw forces all edges from w to the remaining vertices to be opposite.
    have hw' (u : Fin n) (hu : u ∉ s) : c s(w, u) = c s(x, y) := by
      have h := hx' u hu
      have hxu : c s(x, w) = c s(y, z) := hx w hxw.ne.symm hwy hwz
      have hne : c s(w, u) ≠ c s(x, w) := fun he =>
        hxw.2 ⟨u, fun e => hu (by simp [s, e]),
          fun e => hu (by simp [s, e]), h.trans hxu.symm, he⟩
      omega
    by_cases hu : ∃ u, u ∉ s ∧ (uncoveredGraph c).Adj x u
    · obtain ⟨u, hu, hxu⟩ := hu
      refine ⟨w, (degree_le_card_of_neighbors {x, y, z} ?_).trans
        (by simp [hxy.ne, hxz.ne, hyz.ne])⟩
      intro v hwv
      by_contra hv
      have hv' : v ∉ s := by simpa [s, hwv.ne.symm] using hv
      have hred (t : Fin n) (ht : t ∉ s) (htu : t ≠ u) : c s(u, t) = c s(x, y) := by
        have ht' : t ≠ x := fun e => ht (by simp [s, e])
        have hne : c s(u, t) ≠ c s(x, u) := fun h =>
          hxu.2 ⟨t, ht', htu, (hx' t ht).trans (hx' u hu).symm, h⟩
        have h := hx' u hu
        omega
      by_cases hvu : v = u
      · subst v
        have hlt : (insert u s).card < (Finset.univ : Finset (Fin n)).card := by
          rw [Finset.card_insert_of_notMem hu, Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨t, -, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        rw [Finset.mem_insert, not_or] at ht
        exact hwv.2 ⟨t, fun e => ht.2 (by simp [s, e]), ht.1,
          (hw' t ht.2).trans (hw' u hu).symm, (hred t ht.2 ht.1).trans (hw' u hu).symm⟩
      · have hwu : c s(w, u) = c s(w, v) := (hw' u hu).trans (hw' v hv').symm
        have hvu' : c s(v, u) = c s(w, v) := by
          rw [Sym2.eq_swap (a := v) (b := u), hred v hv' hvu, hw' v hv']
        exact hwv.2 ⟨u, fun e => hu (by simp [s, e]), Ne.symm hvu, hwu, hvu'⟩
    · refine ⟨x, (degree_le_card_of_neighbors {y, z, w} ?_).trans ?_⟩
      · intro u hxu
        by_contra hu'
        exact hu ⟨u, fun h => (Finset.mem_insert.mp h).elim (Ne.symm hxu.ne) hu', hxu⟩
      · calc
          ({y, z, w} : Finset (Fin n)).card ≤ ({z, w} : Finset (Fin n)).card + 1 :=
            Finset.card_insert_le ..
          _ ≤ 3 := by simp [hwz.symm]
  · refine ⟨x, (degree_le_card_of_neighbors {y, z} ?_).trans (by simp [hyz.ne])⟩
    intro u hxu
    by_contra hu
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    exact hw ⟨u, hu.1, hu.2, hxu⟩

private lemma exists_centered_triangle {n : ℕ} {c : Sym2 (Fin n) → Fin 2}
    (h : ¬ (uncoveredGraph c).CliqueFree 3) :
    ∃ x y z, (uncoveredGraph c).Adj x y ∧ (uncoveredGraph c).Adj x z ∧
      (uncoveredGraph c).Adj y z ∧ c s(x, z) = c s(x, y) := by
  unfold CliqueFree at h
  push Not at h
  obtain ⟨_, hs⟩ := h
  obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := is3Clique_iff.mp hs
  have hc : c s(x, z) = c s(x, y) ∨ c s(y, z) = c s(x, y) ∨ c s(y, z) = c s(x, z) := by
    omega
  rcases hc with h | h | h
  · exact ⟨x, y, z, hxy, hxz, hyz, h⟩
  · exact ⟨y, x, z, hxy.symm, hyz, hxz, by rwa [Sym2.eq_swap (a := y) (b := x)]⟩
  · exact ⟨z, x, y, hxz.symm, hyz.symm, hxy, by
      rwa [Sym2.eq_swap (a := z) (b := y), Sym2.eq_swap (a := z) (b := x)]⟩

private lemma card_uncoveredGraph_delete {n : ℕ} (c : Sym2 (Fin (n + 1)) → Fin 2)
    (v : Fin (n + 1)) :
    (uncoveredGraph c).edgeFinset.card ≤
      (uncoveredGraph (c ∘ Sym2.map v.succAbove)).edgeFinset.card +
        (uncoveredGraph c).degree v := by
  let G := uncoveredGraph c
  let H := uncoveredGraph (c ∘ Sym2.map v.succAbove)
  have hle : G.deleteIncidenceSet v ≤ H.map v.succAboveEmb := by
    intro x y hxy
    obtain ⟨hxy, hx, hy⟩ := deleteIncidenceSet_adj.mp hxy
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hy
    apply (map_adj_apply (f := v.succAboveEmb)).mpr
    refine ⟨fun e => hxy.ne (congrArg v.succAbove e), ?_⟩
    rintro ⟨z, hzi, hzj, hxz, hyz⟩
    exact hxy.2 ⟨v.succAbove z, Fin.succAbove_right_injective.ne hzi,
      Fin.succAbove_right_injective.ne hzj, hxz, hyz⟩
  have hcard := Finset.card_le_card (edgeFinset_mono hle)
  have hmap := card_edgeFinset_map v.succAboveEmb H
  rw [card_edgeFinset_deleteIncidenceSet] at hcard
  simp only [← Set.ncard_coe_finset, coe_edgeFinset] at hcard hmap ⊢
  change G.edgeSet.ncard ≤ H.edgeSet.ncard + G.degree v
  omega

-- The seven-vertex calculation uses natural numbers as bitsets. Each bit position represents one
-- assignment of colours to all 21 edges; Boolean operations act on all assignments in parallel.
private def assignmentMask (n : ℕ) : ℕ := (1 <<< (2 ^ n)) - 1

private def colorColumns : ℕ → List ℕ
  | 0 => []
  | n + 1 => (assignmentMask n <<< (2 ^ n)) ::
      (colorColumns n).map (fun col => col ||| (col <<< (2 ^ n)))

private lemma testBit_assignmentMask (n i : ℕ) :
    (assignmentMask n).testBit i = decide (i < 2 ^ n) := by
  simp [assignmentMask, Nat.shiftLeft_eq]

private lemma testBit_colorColumns_of_mem {n i c : ℕ} (hc : c ∈ colorColumns n) (hi : 2 ^ n ≤ i) :
    c.testBit i = false := by
  induction n generalizing i c with
  | zero => simp [colorColumns] at hc
  | succ n ih =>
    rw [colorColumns, List.mem_cons, List.mem_map] at hc
    rw [Nat.pow_succ] at hi
    rcases hc with rfl | ⟨b, hb, rfl⟩
    · rw [Nat.testBit_shiftLeft, testBit_assignmentMask]
      simp [show ¬ i - 2 ^ n < 2 ^ n by omega]
    · simp [Nat.testBit_shiftLeft, ih hb (show 2 ^ n ≤ i by omega),
        ih hb (show 2 ^ n ≤ i - 2 ^ n by omega)]

-- Doubling the existing columns and adding a leading bit gives a row for every list of colours.
private lemma exists_color_row (colors : List Bool) :
    ∃ i < 2 ^ colors.length,
      (colorColumns colors.length).map (fun col => col.testBit i) = colors := by
  induction colors with
  | nil => exact ⟨0, by decide, rfl⟩
  | cons b bs ih =>
    obtain ⟨i, hi, h⟩ := ih
    cases b with
    | false =>
      refine ⟨i, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      rw [List.length_cons, colorColumns, List.map_cons, List.map_map]
      congr 1
      · simp [Nat.testBit_shiftLeft, Nat.not_le.mpr hi]
      · refine (List.map_congr_left fun c _ => ?_).trans h
        simp [Nat.testBit_shiftLeft, Nat.not_le.mpr hi]
    | true =>
      have hshift : i + 2 ^ bs.length - 2 ^ bs.length = i := by omega
      have hge : 2 ^ bs.length ≤ i + 2 ^ bs.length := by omega
      refine ⟨i + 2 ^ bs.length, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      rw [List.length_cons, colorColumns, List.map_cons, List.map_map]
      congr 1
      · simp [Nat.testBit_shiftLeft, testBit_assignmentMask, hshift, hge, hi]
      · refine (List.map_congr_left fun c hc => ?_).trans h
        simp [Nat.testBit_shiftLeft, hshift, hge, testBit_colorColumns_of_mem hc hge]

-- Row k of this table has a bit set exactly when at least k of the input masks have it set.
-- For a new mask x the update is "already at least k, or x and previously at least k - 1".
private def thresholdMasks (all : ℕ) (k : ℕ) : List ℕ → List ℕ
  | [] => all :: List.replicate k 0
  | x :: xs =>
    let t := thresholdMasks all k xs
    all :: List.zipWith (fun hi lo => hi ||| (x &&& lo)) t.tail t

private lemma length_thresholdMasks (all k : ℕ) (xs : List ℕ) :
    (thresholdMasks all k xs).length = k + 1 := by
  induction xs with
  | nil => simp [thresholdMasks]
  | cons x xs ih => simp [thresholdMasks, ih]

private lemma testBit_thresholdMasks {all i k : ℕ} (hi : all.testBit i = true)
    (xs : List ℕ) (r : ℕ) (hr : r ≤ k) :
    ((thresholdMasks all k xs)[r]'(by rw [length_thresholdMasks]; omega)).testBit i =
      decide (r ≤ xs.countP (fun b => b.testBit i)) := by
  induction xs generalizing r with
  | nil =>
    cases r with
    | zero => simpa [thresholdMasks] using hi
    | succ r => simp [thresholdMasks, List.getElem_replicate]
  | cons x xs ih =>
    cases r with
    | zero => simpa [thresholdMasks] using hi
    | succ r =>
      simp only [thresholdMasks, List.getElem_cons_succ, List.getElem_zipWith, List.getElem_tail,
        Nat.testBit_or, Nat.testBit_and]
      rw [ih (r + 1) hr, ih r (by omega)]
      cases hx : x.testBit i <;> simp [hx]; omega

private def sevenVertices : List (Fin 7) := [0, 1, 2, 3, 4, 5, 6]

private def sevenPairs : List (Fin 7 × Fin 7) :=
  sevenVertices.flatMap fun x => (sevenVertices.filter fun y => x < y).map (x, ·)

-- The pairs are listed lexicographically by their smaller endpoint, in rows of lengths 6 to 1.
private def edgeIndex (x y : Fin 7) : ℕ :=
  let a := min x.val y.val
  let b := max x.val y.val
  a * (13 - a) / 2 + b - (a + 1)

private lemma lookup_sevenPairs : ∀ x y : Fin 7, x ≠ y →
    (sevenPairs[edgeIndex x y]?).map (fun p => s(p.1, p.2)) = some s(x, y) := by decide

private lemma mem_sevenPairs : ∀ p : Fin 7 × Fin 7, p ∈ sevenPairs ↔ p.1 < p.2 := by decide

private def edgeColumn (colors : List ℕ) (x y : Fin 7) : ℕ := colors[edgeIndex x y]?.getD 0

private def noMonoColumn (colors : List ℕ) (x y z : Fin 7) : ℕ :=
  let all := assignmentMask 21
  let e := edgeColumn colors x y
  all ^^^ ((all ^^^ (edgeColumn colors x z ^^^ e)) &&& (all ^^^ (edgeColumn colors y z ^^^ e)))

private def uncoveredColumn (colors : List ℕ) (p : Fin 7 × Fin 7) : ℕ :=
  ((sevenVertices.filter fun z => z ≠ p.1 ∧ z ≠ p.2).map
    (noMonoColumn colors p.1 p.2)).foldr (· &&& ·) (assignmentMask 21)

private lemma testBit_foldr_and {α : Type*} (xs : List α) (f : α → ℕ) {all i : ℕ}
    (hi : all.testBit i = true) :
    ((xs.map f).foldr (· &&& ·) all).testBit i = true ↔
      ∀ x ∈ xs, (f x).testBit i = true := by
  induction xs with
  | nil => simp [hi]
  | cons x xs ih => simp [ih]

private lemma same_color_bit : ∀ a b : Fin 2,
    (!(decide (a = 1) ^^ decide (b = 1))) = decide (a = b) := by decide

private lemma testBit_uncoveredColumn (c : Sym2 (Fin 7) → Fin 2) {i : ℕ}
    (hi : (assignmentMask 21).testBit i = true)
    (hbits : ∀ x y : Fin 7, x ≠ y →
      (edgeColumn (colorColumns 21) x y).testBit i = decide (c s(x, y) = 1))
    (p : Fin 7 × Fin 7) (hp : p.1 < p.2) :
    (uncoveredColumn (colorColumns 21) p).testBit i = true ↔ (uncoveredGraph c).Adj p.1 p.2 := by
  rw [uncoveredColumn, testBit_foldr_and _ _ hi]
  have hz : ∀ z : Fin 7, z ∈ sevenVertices := by decide
  have hno (z : Fin 7) (h₁ : z ≠ p.1) (h₂ : z ≠ p.2) :
      (noMonoColumn (colorColumns 21) p.1 p.2 z).testBit i = true ↔
        ¬ (c s(p.1, z) = c s(p.1, p.2) ∧ c s(p.2, z) = c s(p.1, p.2)) := by
    simp [noMonoColumn, Nat.testBit_xor, hi, hbits _ _ (Ne.symm h₁),
      hbits _ _ (Ne.symm h₂), hbits _ _ hp.ne, same_color_bit]
    tauto
  refine ⟨fun h => ⟨hp.ne, ?_⟩, fun h z hz' => ?_⟩
  · rintro ⟨z, h₁, h₂, hc₁, hc₂⟩
    exact (hno z h₁ h₂).mp (h z (List.mem_filter.mpr ⟨hz z, by simp [h₁, h₂]⟩)) ⟨hc₁, hc₂⟩
  · obtain ⟨_, hz'⟩ := List.mem_filter.mp hz'
    have ⟨h₁, h₂⟩ := of_decide_eq_true hz'
    exact (hno z h₁ h₂).mpr fun ⟨hc₁, hc₂⟩ => h.2 ⟨z, h₁, h₂, hc₁, hc₂⟩

-- No row has 13 or more uncovered pairs. Verify the zero mask by kernel reduction.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- The closed mask calculation uses the larger limits to evaluate a table with 2^21 bits per mask.
private lemma seven_checked :
    let masks := sevenPairs.map (uncoveredColumn (colorColumns 21))
    (thresholdMasks (assignmentMask 21) 13 masks)[13]?.getD 0 = 0 := by
  decide +kernel

private lemma card_uncoveredGraph_seven (c : Sym2 (Fin 7) → Fin 2) :
    (uncoveredGraph c).edgeFinset.card ≤ 7 ^ 2 / 4 := by
  let colors := sevenPairs.map fun p => decide (c s(p.1, p.2) = 1)
  have hl : colors.length = 21 := by rw [List.length_map]; decide
  obtain ⟨i, hi, hr⟩ := exists_color_row colors
  rw [hl] at hi hr
  have hall : (assignmentMask 21).testBit i = true :=
    (testBit_assignmentMask 21 i).trans (decide_eq_true hi)
  have hbits (x y : Fin 7) (hne : x ≠ y) :
      (edgeColumn (colorColumns 21) x y).testBit i = decide (c s(x, y) = 1) := by
    have h := congrArg (fun l : List Bool => l[edgeIndex x y]?) hr
    simp only [colors, List.getElem?_map] at h
    change _ = (sevenPairs[edgeIndex x y]?).map
      ((fun e => decide (c e = 1)) ∘ (fun p => s(p.1, p.2))) at h
    rw [← Option.map_map, lookup_sevenPairs x y hne] at h
    have h' := congrArg (fun o : Option Bool => o.getD false) h
    cases hp : (colorColumns 21)[edgeIndex x y]? <;> simpa [edgeColumn, hp] using h'
  let masks := sevenPairs.map (uncoveredColumn (colorColumns 21))
  have htest := testBit_thresholdMasks hall masks 13 (by rfl)
  have hidx : 13 < (thresholdMasks (assignmentMask 21) 13 masks).length := by
    rw [length_thresholdMasks]
    decide
  have hz : (thresholdMasks (assignmentMask 21) 13 masks)[13]'hidx = 0 := by
    have hc : (thresholdMasks (assignmentMask 21) 13 masks)[13]?.getD 0 = 0 := seven_checked
    rwa [List.getElem?_eq_getElem hidx, Option.getD_some] at hc
  rw [hz] at htest
  have hbound : masks.countP (fun b => b.testBit i) ≤ 12 := by
    by_contra h
    have hge : 13 ≤ masks.countP (fun b => b.testBit i) := by omega
    simp [hge] at htest
  let pTest := (fun b : ℕ => b.testBit i) ∘ uncoveredColumn (colorColumns 21)
  have hset : (sevenPairs.filter pTest).toFinset =
      Finset.univ.filter fun p : Fin 7 × Fin 7 => p.1 < p.2 ∧ (uncoveredGraph c).Adj p.1 p.2 := by
    apply Finset.ext
    intro p
    rw [List.mem_toFinset, List.mem_filter, Finset.mem_filter, mem_sevenPairs]
    simpa only [Finset.mem_univ, true_and, pTest, Function.comp_apply] using
      (and_congr_right fun hp => testBit_uncoveredColumn c hall hbits p hp)
  have hnd : sevenPairs.Nodup := by decide
  rw [← card_ordered_pairs, ← hset, List.toFinset_card_of_nodup (hnd.filter _),
    ← List.countP_eq_length_filter]
  change sevenPairs.countP pTest ≤ 12
  simpa only [masks, List.countP_map] using hbound

private lemma card_uncoveredGraph_le : ∀ n : ℕ, 7 ≤ n → ∀ c : Sym2 (Fin n) → Fin 2,
    (uncoveredGraph c).edgeFinset.card ≤ n ^ 2 / 4 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact card_uncoveredGraph_seven
  | succ n hn ih =>
    intro c
    by_cases h : (uncoveredGraph c).CliqueFree 3
    · simpa only [Fintype.card_fin, turanNumber_two] using h.card_edgeFinset_le (r := 2)
    · obtain ⟨x, y, z, hxy, hxz, hyz, hc⟩ := exists_centered_triangle h
      obtain ⟨v, hv⟩ := exists_degree_le_three_of_center (by omega) hxy hxz hyz hc
      have harith : n ^ 2 + 3 * 4 ≤ (n + 1) ^ 2 := by
        rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring]
        omega
      calc
        (uncoveredGraph c).edgeFinset.card ≤ n ^ 2 / 4 + 3 :=
          (card_uncoveredGraph_delete c v).trans (Nat.add_le_add (ih _) hv)
        _ = (n ^ 2 + 3 * 4) / 4 := (Nat.add_mul_div_right _ _ (by decide)).symm
        _ ≤ (n + 1) ^ 2 / 4 := Nat.div_le_div_right harith

/--
Resolved true: Keevash and Sudakov proved that for every `n ≥ 7` every red/blue colouring of the
edges of `K_n` has at most `⌊n²/4⌋` edges in no monochromatic triangle (the maximum is `C(n, 2)` for
`n ≤ 5` and `10` for `n = 6`); erdosproblems.com/639 lists the problem as proved. Source: T. F.
Bloom, Erdős Problems, Problem #639, https://www.erdosproblems.com/639 (status PROVED (LEAN));
resolution: P. Keevash and B. Sudakov, On the number of edges not covered by monochromatic copies of
a fixed graph, J. Combin. Theory Ser. B (2004), 41-53, erdosproblems.com/639: the correct threshold
is ⌊n²/4⌋ for all n ≥ 7, C(n, 2) for n ≤ 5 and 10 for n = 6 (Theorem 1.1 as cited in
formal-conjectures), https://www.erdosproblems.com/639.
-/
public theorem uncoveredEdgesAtMostQuarter_holds : uncoveredEdgesAtMostQuarter := by
  intro n hn c
  rw [← card_uncoveredGraph]
  exact card_uncoveredGraph_le n hn c

end MathlibExt.GraphTheory.MonochromaticTriangleUncoveredEdgesErdosProblem639Wanted
