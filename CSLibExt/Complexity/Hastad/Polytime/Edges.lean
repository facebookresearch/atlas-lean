/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Hastad.Game
public import Mathlib.Data.List.OfFn

/-!
# Projection games as concrete edge lists

A projection `π : Fin LA → Fin LB` is represented by its table `[π 0, …, π (LA - 1)]` of natural
numbers, and an edge `(u, v, π)` of an indexed projection game by the triple `(u, v, table)`. This
file computes the tables of products, powers and padding of games directly on these lists, so
that the constructions of `CSLibExt.Complexity.Hastad.Game` become functions between bitstring
encodable types.
-/

@[expose] public section

namespace Cslib.Complexity.Hastad

/-- **Table of a projection.** For `π : Fin LA → Fin LB`, the list `[π 0, …, π (LA - 1)]` of
values of `π`, read as natural numbers. -/
def projTable {LA LB : ℕ} (π : Fin LA → Fin LB) : List ℕ :=
  List.ofFn fun a => (π a : ℕ)

/-- **A projection is determined by its table.** If `projTable π = projTable π'` then
`π = π'`. -/
theorem projTable_injective {LA LB : ℕ} :
    Function.Injective (projTable : (Fin LA → Fin LB) → List ℕ) := by
  intro π π' h
  funext a
  exact Fin.ext (congrFun (List.ofFn_injective h) a)

/-- **Product of tables.** For tables `t` of `π : Fin LA → Fin LB` and `t'` of a projection with
`LB'` output labels, the list of `b' + LB' * b` over `b ∈ t` (outer) and `b' ∈ t'` (inner); it is
the table of the product projection (`projTable_prodProj`). -/
def tableProd (LB' : ℕ) (t t' : List ℕ) : List ℕ :=
  t.flatMap fun b => t'.map fun b' => b' + LB' * b

/-- **Table of a product projection.** The table of `prodProj π π'` is
`tableProd LB' (projTable π) (projTable π')`. -/
theorem projTable_prodProj {LA LB LA' LB' : ℕ} (π : Fin LA → Fin LB) (π' : Fin LA' → Fin LB') :
    projTable (IGame.prodProj π π') = tableProd LB' (projTable π) (projTable π') := by
  unfold projTable tableProd
  rw [List.ofFn_mul, List.flatMap_def, List.map_ofFn]
  congr 1
  refine congrArg List.ofFn (funext fun i => ?_)
  simp only [Function.comp_apply, List.map_ofFn]
  refine congrArg List.ofFn (funext fun j => ?_)
  have hj := j.isLt
  have hdiv : (i * LA' + j : ℕ) / LA' = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  have hmod : (i * LA' + j : ℕ) % LA' = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  simp [IGame.prodProj, finProdFinEquiv, Fin.divNat, Fin.modNat, hdiv, hmod]

/-- **Edge list of a game.** The edges `(u, v, π)` of `G`, in order, as triples
`(u, v, projTable π)`. -/
def IGame.encEdges (G : IGame) : List (ℕ × ℕ × List ℕ) :=
  G.edges.map fun e => (e.1, e.2.1, projTable e.2.2)

/-- **Product of edge lists.** For edge lists `es`, `fs` and numbers `nU'`, `nV'`, `LB'`, the list
of `(u' + nU' * u, v' + nV' * v, tableProd LB' t t')` over `(u, v, t) ∈ es` (outer) and
`(u', v', t') ∈ fs` (inner). -/
def edgesProd (nU' nV' LB' : ℕ) (es fs : List (ℕ × ℕ × List ℕ)) : List (ℕ × ℕ × List ℕ) :=
  es.flatMap fun e => fs.map fun f =>
    (f.1 + nU' * e.1, f.2.1 + nV' * e.2.1, tableProd LB' e.2.2 f.2.2)

/-- **Edge list of a product game.** The edge list of `G.prod H` is
`edgesProd H.nU H.nV H.LB G.encEdges H.encEdges`. -/
theorem IGame.encEdges_prod (G H : IGame) :
    (G.prod H).encEdges = edgesProd H.nU H.nV H.LB G.encEdges H.encEdges := by
  simp only [IGame.encEdges, IGame.prod, edgesProd, List.map_flatMap, List.flatMap_map,
    List.map_map]
  congr 1
  funext e
  congr 1
  funext f
  simp [projTable_prodProj]

/-- **Powers of an edge list.** `edgesPow nU nV LB es 0 = [(0, 0, [0])]` and
`edgesPow nU nV LB es (k + 1)` is
`edgesProd (nU ^ k) (nV ^ k) (LB ^ k) es (edgesPow nU nV LB es k)`. -/
def edgesPow (nU nV LB : ℕ) (es : List (ℕ × ℕ × List ℕ)) : ℕ → List (ℕ × ℕ × List ℕ)
  | 0 => [(0, 0, [0])]
  | k + 1 => edgesProd (nU ^ k) (nV ^ k) (LB ^ k) es (edgesPow nU nV LB es k)

/-- **Left vertices of a power.** `(G.pow k).nU = G.nU ^ k`. -/
theorem IGame.pow_nU (G : IGame) (k : ℕ) : (G.pow k).nU = G.nU ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [IGame.pow, IGame.prod, ih, pow_succ']

/-- **Right vertices of a power.** `(G.pow k).nV = G.nV ^ k`. -/
theorem IGame.pow_nV (G : IGame) (k : ℕ) : (G.pow k).nV = G.nV ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [IGame.pow, IGame.prod, ih, pow_succ']

/-- **Left labels of a power.** `(G.pow k).LA = G.LA ^ k`. -/
theorem IGame.pow_LA (G : IGame) (k : ℕ) : (G.pow k).LA = G.LA ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [IGame.pow, IGame.prod, ih, pow_succ']

/-- **Right labels of a power.** `(G.pow k).LB = G.LB ^ k`. -/
theorem IGame.pow_LB (G : IGame) (k : ℕ) : (G.pow k).LB = G.LB ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [IGame.pow, IGame.prod, ih, pow_succ']

/-- **Edge list of a power.** The edge list of `G.pow k` is
`edgesPow G.nU G.nV G.LB G.encEdges k`. -/
theorem IGame.encEdges_pow (G : IGame) (k : ℕ) :
    (G.pow k).encEdges = edgesPow G.nU G.nV G.LB G.encEdges k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [IGame.pow, IGame.encEdges_prod, ih, IGame.pow_nU, IGame.pow_nV, IGame.pow_LB]
    rfl

/-- **Edge list of the padding game.** The edge list of `padGame M` is `[(0, 0, t)]`, where `t`
is the list of `M` zeros. -/
theorem IGame.encEdges_padGame (M : ℕ) :
    (IGame.padGame M).encEdges = [(0, 0, List.replicate M 0)] := by
  simp [IGame.encEdges, IGame.padGame, projTable]

end Cslib.Complexity.Hastad
