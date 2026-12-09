/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Strongly regular graphs with `λ = 1` and rank `3` (Kourovka Notebook Problem 10.28)

The counterexample uses the `q = 5` Cossidente–Penttila construction. Its vertices are normalized
`𝔽₅`-lines in `𝔽₂₅³`, with coordinates in the basis `1, s`, where `s² = 2`. We select the lines
with `xy + z² = ±s` and the lines with `xy + z² = 0` whose first nonzero entry among `x, y`
is a square in `𝔽₂₅`. Adjacency of distinct lines is orthogonality for the trace of the polar form.

To check the strongly regular parameters, five explicit graph automorphisms reduce the first
vertex to one of two representatives. We count neighbors at those representatives and common
neighbors with every possible second vertex. To rule out rank three, we distinguish two nonedges
by counting vertices with no neighbor in their common neighborhood. No description of the full
automorphism group is needed.
-/

namespace MathlibExt.GraphTheory.StronglyRegularLambdaOneRankThreeKourovka10Problem28Wanted

open SimpleGraph

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Coordinates of `a + b s` in the quadratic extension, with `s² = 2`. -/
private structure Quad where
  re : ZMod 5
  im : ZMod 5
  deriving DecidableEq

private def Quad.zero : Quad := ⟨0, 0⟩
private def Quad.one : Quad := ⟨1, 0⟩
private def Quad.add (a b : Quad) : Quad := ⟨a.re + b.re, a.im + b.im⟩
private def Quad.sub (a b : Quad) : Quad := ⟨a.re - b.re, a.im - b.im⟩
private def Quad.realMul (a b : Quad) : ZMod 5 := a.re * b.re + 2 * a.im * b.im
private def Quad.mul (a b : Quad) : Quad := ⟨a.realMul b, a.re * b.im + a.im * b.re⟩
private def Quad.scale (c : ZMod 5) (a : Quad) : Quad := ⟨c * a.re, c * a.im⟩
private def Quad.conj (a : Quad) : Quad := ⟨a.re, -a.im⟩
private def Quad.inv (a : Quad) : Quad := a.conj.scale ((a.realMul a.conj) ^ 3)
private def Quad.decode (j : ℕ) : Quad := ⟨((j / 5 : ℕ) : ZMod 5), ((j % 5 : ℕ) : ZMod 5)⟩
private def Quad.code (a : Quad) : ℕ := 5 * a.re.val + a.im.val

private structure Point where
  x : Quad
  y : Quad
  z : Quad
  deriving DecidableEq

private abbrev Vertex := Fin 378

/-- The consecutive blocks for `x ≠ 0` are indexed by normalized `x`, then by `z`, then by `Q`.
For `x = 0` the three entries have `z = 0` and `y = 1, 1+s, 1-s`. -/
private def point (v : Vertex) : Point :=
  let i := v.val
  if i < 3 then ⟨Quad.zero, ⟨1, if i = 2 then 4 else i⟩, Quad.zero⟩ else
    let (x, offset, width) : Quad × ℕ × ℕ :=
      if i < 53 then (⟨0, 1⟩, 3, 2)
      else if i < 128 then (⟨1, 0⟩, 53, 3)
      else if i < 203 then (⟨1, 1⟩, 128, 3)
      else if i < 253 then (⟨1, 2⟩, 203, 2)
      else if i < 303 then (⟨1, 3⟩, 253, 2)
      else (⟨1, 4⟩, 303, 3)
    let z := Quad.decode ((i - offset) / width)
    let j := (i - offset) % width
    let b : ZMod 5 := if j + 1 = width then 4 else if j + 2 = width then 1 else 0
    ⟨x, x.inv.mul ((⟨0, b⟩ : Quad).sub (z.mul z)), z⟩

/-- Decode the block index of a normalized selected point. The generator checks below verify
that the decoded points actually equal the required projective images. -/
private def index (p : Point) : Vertex :=
  if p.x = Quad.zero then Fin.ofNat _ (if p.y.im = 4 then 2 else p.y.im.val) else
    let (offset, width) : ℕ × ℕ :=
      if p.x.re = 0 then (3, 2)
      else if p.x.im = 0 then (53, 3)
      else if p.x.im = 1 then (128, 3)
      else if p.x.im = 2 then (203, 2)
      else if p.x.im = 3 then (253, 2)
      else (303, 3)
    let b := ((p.x.mul p.y).add (p.z.mul p.z)).im
    Fin.ofNat _ (offset + width * p.z.code + (if b = 4 then width - 1
      else if b = 1 then width - 2 else 0))

/-- The real part of the polarization of `xy + z²`. The trace is twice this value. -/
private def polar (p q : Point) : ZMod 5 :=
  p.x.realMul q.y + p.y.realMul q.x + 2 * p.z.realMul q.z

private def graph : SimpleGraph Vertex where
  Adj v w := v ≠ w ∧ polar (point v) (point w) = 0
  symm := ⟨by
    intro v w h
    refine ⟨h.1.symm, ?_⟩
    convert h.2 using 1
    unfold polar Quad.realMul
    ring⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private inductive Move
  | swap | shearOne | shearS | diagonal | conjugate

/-- `(x, y, z) ↦ (x, y - 2tz - t²x, z + tx)` preserves `xy + z²`. -/
private def shear (t : Quad) (p : Point) : Point :=
  let tx := t.mul p.x
  ⟨p.x, p.y.sub (((t.mul p.z).scale 2).add (t.mul tx)), p.z.add tx⟩

private def rawMove (g : Move) (backward : Bool) (p : Point) : Point :=
  match g with
  | .swap => ⟨p.y, p.x, p.z⟩
  | .shearOne => shear ⟨if backward then -1 else 1, 0⟩ p
  | .shearS => shear ⟨0, if backward then -1 else 1⟩ p
  | .diagonal =>
    let a : Quad := ⟨1, 1⟩
    let b : Quad := ⟨-1, 1⟩
    if backward then ⟨b.mul p.x, a.mul p.y, p.z⟩ else ⟨a.mul p.x, b.mul p.y, p.z⟩
  | .conjugate => ⟨p.x.conj, p.y.conj, p.z.conj⟩

private theorem polar_rawMove (g : Move) (p q : Point) :
    polar (rawMove g false p) (rawMove g false q) = polar p q := by
  cases g <;> simp only [rawMove, Bool.false_eq_true, ↓reduceIte, shear, polar, Quad.realMul,
    Quad.add, Quad.sub, Quad.mul, Quad.scale, Quad.conj] <;> ring

private def firstNonzero (p : Point) : ZMod 5 :=
  if p.x.re ≠ 0 then p.x.re else if p.x.im ≠ 0 then p.x.im
  else if p.y.re ≠ 0 then p.y.re else if p.y.im ≠ 0 then p.y.im
  else if p.z.re ≠ 0 then p.z.re else if p.z.im ≠ 0 then p.z.im else 1

private theorem firstNonzero_ne (p : Point) : firstNonzero p ≠ 0 := by
  unfold firstNonzero
  split <;> try assumption
  split <;> try assumption
  split <;> try assumption
  split <;> try assumption
  split <;> try assumption
  split <;> simp_all

private def scalePoint (c : ZMod 5) (p : Point) : Point :=
  ⟨p.x.scale c, p.y.scale c, p.z.scale c⟩

private def normalize (p : Point) : Point := scalePoint (firstNonzero p ^ 3) p

private theorem polar_scale (c d : ZMod 5) (p q : Point) :
    polar (scalePoint c p) (scalePoint d q) = c * d * polar p q := by
  unfold polar scalePoint Quad.scale Quad.realMul
  ring

private def step (g : Move) (backward : Bool) (v : Vertex) : Vertex :=
  index (normalize (rawMove g backward (point v)))

/-- Every block checks 21 of the 378 labels so the kernel can release its reduction cache
between blocks. The division algorithm gives exhaustive coverage. -/
private def block (p : Vertex → Bool) (b : Fin 18) : Bool :=
  (List.finRange 21).all fun j => p ⟨21 * b.val + j.val, by omega⟩

private theorem of_blocks {p : Vertex → Bool} (h : ∀ b, block p b = true) (v : Vertex) :
    p v = true := by
  let b : Fin 18 := ⟨v.val / 21, by omega⟩
  let j : Fin 21 := ⟨v.val % 21, by omega⟩
  have hj := List.all_eq_true.mp (h b) j (List.mem_finRange j)
  have hv : (⟨21 * b.val + j.val, by omega⟩ : Vertex) = v := by
    apply Fin.ext
    dsimp [b, j]
    omega
  rwa [hv] at hj

private def moveOK (g : Move) (v : Vertex) : Bool :=
  decide (point (step g false v) = normalize (rawMove g false (point v)) ∧
    step g true (step g false v) = v ∧ step g false (step g true v) = v)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
-- The kernel reduces all five generators and both inverse compositions on 378 labels.
private theorem moves_checked (g : Move) (v : Vertex) : moveOK g v = true := by
  apply of_blocks (v := v)
  intro b
  cases g <;> fin_cases b <;> decide +kernel

private theorem move_spec (g : Move) (v : Vertex) :
    point (step g false v) = normalize (rawMove g false (point v)) ∧
    step g true (step g false v) = v ∧ step g false (step g true v) = v :=
  of_decide_eq_true (moves_checked g v)

private def automorphism (g : Move) : graph ≃g graph where
  toFun := step g false
  invFun := step g true
  left_inv v := (move_spec g v).2.1
  right_inv v := (move_spec g v).2.2
  map_rel_iff' := by
    intro v w
    change (step g false v ≠ step g false w ∧
      polar (point (step g false v)) (point (step g false w)) = 0) ↔
      (v ≠ w ∧ polar (point v) (point w) = 0)
    rw [(move_spec g v).1, (move_spec g w).1, normalize, normalize, polar_scale,
      polar_rawMove]
    have hscale : firstNonzero (rawMove g false (point v)) ^ 3 *
        firstNonzero (rawMove g false (point w)) ^ 3 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (firstNonzero_ne _)) (pow_ne_zero _ (firstNonzero_ne _))
    simp only [mul_eq_zero, hscale, false_or]
    constructor
    · exact fun h => ⟨fun hv => h.1 (congrArg (step g false) hv), h.2⟩
    · refine fun h => ⟨fun hv => h.1 ?_, h.2⟩
      simpa only [(move_spec g v).2.1, (move_spec g w).2.1] using congrArg (step g true) hv

private def runMoves (gs : List Move) (v : Vertex) : Vertex :=
  gs.foldl (fun u g => step g false u) v

private theorem movesIso (gs : List Move) (v : Vertex) :
    ∃ σ : graph ≃g graph, σ v = runMoves gs v := by
  induction gs generalizing v with
  | nil => exact ⟨RelIso.refl _, rfl⟩
  | cons g gs ih =>
    obtain ⟨σ, hσ⟩ := ih (step g false v)
    exact ⟨(automorphism g).trans σ, hσ⟩

/-- Bring `z` to zero by a shear, swap if needed to obtain square `x`, then normalize `x` to
`1` with multiplication by `1+s`. Conjugation changes `Q = -s` to `Q = s`. -/
private def route (v : Vertex) : List Move :=
  let swapBefore := if (point v).x = Quad.zero then [Move.swap] else []
  let u := runMoves swapBefore v
  let p := point u
  let t := (Quad.zero.sub p.z).mul p.x.inv
  let shearMoves := List.replicate t.re.val Move.shearOne ++ List.replicate t.im.val Move.shearS
  let w := runMoves shearMoves u
  let x := (point w).x
  let swapAfter := if x.re = 0 ∨ x.im = 2 ∨ x.im = 3 then [Move.swap] else []
  let w := runMoves swapAfter w
  let diagMoves := if (point w).x = Quad.one then [] else
    if (point (step .diagonal false w)).x = Quad.one then [Move.diagonal]
    else [Move.diagonal, Move.diagonal]
  let y := (point (runMoves diagMoves w)).y
  swapBefore ++ shearMoves ++ swapAfter ++ diagMoves ++
    (if y.im = 4 then [Move.conjugate] else [])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
-- The kernel evaluates the reducing route at each of the 378 vertices.
private theorem route_checked (v : Vertex) :
    runMoves (route v) v = 53 ∨ runMoves (route v) v = 54 := by
  have h := of_blocks (p := fun u => decide (runMoves (route u) u = 53 ∨
    runMoves (route u) u = 54)) (by intro b; fin_cases b <;> decide +kernel) v
  exact of_decide_eq_true h

private def neighbors (v : Vertex) : List Vertex :=
  (List.finRange 378).filter fun t => decide (graph.Adj v t)

private def common (v w : Vertex) : List Vertex :=
  (neighbors v).filter fun t => decide (graph.Adj w t)

private theorem mem_neighbors (v t : Vertex) : t ∈ neighbors v ↔ graph.Adj v t := by
  simp [neighbors, List.mem_finRange]

private theorem mem_common (v w t : Vertex) :
    t ∈ common v w ↔ graph.Adj v t ∧ graph.Adj w t := by
  simp [common, mem_neighbors]

private theorem card_from_list {P : Vertex → Prop} [Fintype {t // P t}]
    (l : List Vertex) (hn : l.Nodup) (hm : ∀ v, v ∈ l ↔ P v) :
    l.length = Fintype.card {t // P t} :=
  (List.toFinset_card_of_nodup hn).symm.trans
    (Fintype.card_of_subtype l.toFinset (fun v => List.mem_toFinset.trans (hm v))).symm

private theorem degree_eq_length (v : Vertex) : graph.degree v = (neighbors v).length := by
  rw [← graph.card_neighborSet_eq_degree]
  exact (card_from_list _ ((List.nodup_finRange _).filter _) (mem_neighbors v)).symm

private theorem common_card (v w : Vertex) :
    Fintype.card (graph.commonNeighbors v w) = (common v w).length :=
  (card_from_list _ (((List.nodup_finRange _).filter _).filter _) (mem_common v w)).symm

private theorem common_image (σ : graph ≃g graph) (v w : Vertex) :
    Fintype.card (graph.commonNeighbors v w) =
      Fintype.card (graph.commonNeighbors (σ v) (σ w)) :=
  Fintype.card_congr (σ.toEquiv.subtypeEquiv fun t => by
    change (graph.Adj v t ∧ graph.Adj w t) ↔
      (graph.Adj (σ v) (σ t) ∧ graph.Adj (σ w) (σ t))
    simp only [σ.map_adj_iff])

private theorem degree_image (σ : graph ≃g graph) (v : Vertex) :
    graph.degree v = graph.degree (σ v) := by
  rw [← graph.card_neighborSet_eq_degree, ← graph.card_neighborSet_eq_degree]
  exact Fintype.card_congr (σ.toEquiv.subtypeEquiv fun t => by
    change graph.Adj v t ↔ graph.Adj (σ v) (σ t)
    exact σ.map_adj_iff.symm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
-- Computing finite neighbor lists uses more than the default reduction budget.
private theorem root_degree : (neighbors 53).length = 52 ∧ (neighbors 54).length = 52 := by
  decide +kernel

/-- For a representative the second vertex ranges over all 378 labels. The diagonal is skipped;
all other pairs are tested using `1` on edges and `8` on nonedges. -/
private def pairOK (r : Vertex) (ns : List Vertex) (v : Vertex) : Bool :=
  decide (r = v) || (ns.countP fun t => decide (graph.Adj v t)) ==
    (if graph.Adj r v then 1 else 8)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
-- Computing finite neighbor lists uses more than the default reduction budget.
private theorem root_pairs (r : Vertex) (hr : r = 53 ∨ r = 54) (v : Vertex) :
    pairOK r (neighbors r) v = true := by
  rcases hr with rfl | rfl <;>
    apply of_blocks (v := v) <;> intro b <;> fin_cases b <;> decide +kernel

private theorem graph_common_count (v w : Vertex) (hvw : v ≠ w) :
    Fintype.card (graph.commonNeighbors v w) = if graph.Adj v w then 1 else 8 := by
  obtain ⟨σ, hσ⟩ := movesIso (route v) v
  have hr : σ v = 53 ∨ σ v = 54 := hσ ▸ route_checked v
  have hn : σ v ≠ σ w := fun h => hvw (σ.injective h)
  have h := root_pairs (σ v) hr (σ w)
  simp only [pairOK, decide_eq_false_iff_not.mpr hn, Bool.false_or, beq_iff_eq,
    List.countP_eq_length_filter] at h
  rw [common_image σ, common_card, common, h]
  simp only [σ.map_adj_iff]

private theorem graph_srg : graph.IsSRGWith 378 52 1 8 where
  card := Fintype.card_fin 378
  regular v := by
    obtain ⟨σ, hσ⟩ := movesIso (route v) v
    have hr : σ v = 53 ∨ σ v = 54 := hσ ▸ route_checked v
    rw [degree_image σ, degree_eq_length]
    rcases hr with h | h <;> rw [h]
    · exact root_degree.1
    · exact root_degree.2
  of_adj v w ha := by simpa only [ha, ite_true] using graph_common_count v w ha.ne
  of_not_adj v w hvw ha := by simpa only [ha, ite_false] using graph_common_count v w hvw

/-- Vertices that have no neighbor in the common neighborhood of `v` and `w`. -/
private def avoids (c : List Vertex) (t : Vertex) : Bool :=
  c.all fun x => !(decide (graph.Adj t x))

private def avoiders (v w : Vertex) : Finset Vertex :=
  ((List.finRange 378).filter (avoids (common v w))).toFinset

private theorem mem_avoiders (v w t : Vertex) :
    t ∈ avoiders v w ↔ ∀ x, graph.Adj v x → graph.Adj w x → ¬ graph.Adj t x := by
  simp [avoiders, avoids, List.all_eq_true, mem_common, and_imp]

private theorem avoiders_image (σ : graph ≃g graph) (v w : Vertex) :
    (avoiders v w).card = (avoiders (σ v) (σ w)).card := by
  apply Finset.card_bijective σ σ.toEquiv.bijective
  intro t
  rw [mem_avoiders, mem_avoiders]
  constructor
  · intro h x
    obtain ⟨y, rfl⟩ := σ.toEquiv.surjective x
    change graph.Adj (σ v) (σ y) → graph.Adj (σ w) (σ y) → ¬ graph.Adj (σ t) (σ y)
    simpa only [σ.map_adj_iff] using h y
  · intro h x
    simpa only [σ.map_adj_iff] using h (σ x)

private theorem avoiders_card (v w : Vertex) : (avoiders v w).card =
    (List.finRange 378).countP (avoids (common v w)) := by
  rw [avoiders, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
    List.countP_eq_length_filter]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
-- Computing finite neighbor lists uses more than the default reduction budget.
private theorem avoiders_0_53 : (avoiders 0 53).card = 136 := by
  rw [avoiders_card]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
-- Computing finite neighbor lists uses more than the default reduction budget.
private theorem avoiders_0_54 : (avoiders 0 54).card = 120 := by
  rw [avoiders_card]
  decide +kernel

private theorem different_nonedges : ¬ ∃ σ : graph ≃g graph, σ 0 = 0 ∧ σ 53 = 54 := by
  rintro ⟨σ, h0, h53⟩
  have h := avoiders_image σ 0 53
  rw [h0, h53, avoiders_0_53, avoiders_0_54] at h
  omega

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 10.28 (A. A.
Makhnëv). UnsolvedMath record UM-00700643 (`KOU-10.28`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Strongly regular is Mathlib's `SimpleGraph.IsSRGWith n k 1 μ` on a finite vertex type. Rank `3`
means that the automorphism group is transitive on vertices, on ordered pairs of adjacent vertices
and on ordered pairs of distinct non-adjacent vertices. With this reading the degenerate graphs that
`IsSRGWith` admits with `λ = 1` (complete graphs, empty graphs, disjoint unions of triangles) have
rank `3`, so they are not counterexamples.
-/

@[expose] public section

/-- `G` has rank `3`: its automorphism group is transitive on vertices, on ordered pairs of
adjacent vertices and on ordered pairs of distinct non-adjacent vertices. The predicate does not
require the class of edges or the class of non-edges to be nonempty: for example `K₃`, which has
no two distinct non-adjacent vertices, satisfies it. -/
def IsRankThree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v u' v' : V,
    ((u = v ∧ u' = v') ∨ (G.Adj u v ∧ G.Adj u' v') ∨
      (u ≠ v ∧ ¬ G.Adj u v ∧ u' ≠ v' ∧ ¬ G.Adj u' v')) →
      ∃ σ : G ≃g G, σ u = u' ∧ σ v = v'

/-- Kourovka 10.28 (A. A. Makhnëv): every finite strongly regular graph with `λ = 1` has
rank `3`. -/
def lambdaOneStronglyRegularIsRankThree : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (n k μ : ℕ),
    G.IsSRGWith n k 1 μ → IsRankThree G

end

/--
Resolved false: the Kourovka Archive answers 10.28 "No, not always", citing Cossidente and Penttila
(2005): some finite strongly regular graph with `λ = 1` does not have rank `3`. Source: E. I.
Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 10.28 (A. A. Makhnëv);
resolution: A. Cossidente and T. Penttila, Hemisystems on the Hermitian surface, J. London Math.
Soc. (2) 72 (2005), 731-741, Kourovka Archive, Problem 10.28 ("No, not always").
-/
public theorem lambdaOneStronglyRegularIsRankThree_refuted :
    ¬ lambdaOneStronglyRegularIsRankThree := by
  intro h
  have hr := h Vertex graph 378 52 8 graph_srg
  apply different_nonedges
  apply hr 0 53 0 54
  exact Or.inr (Or.inr (by decide +kernel))

end MathlibExt.GraphTheory.StronglyRegularLambdaOneRankThreeKourovka10Problem28Wanted
