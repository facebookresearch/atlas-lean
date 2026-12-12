/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.LineGraphSpanningTrees
import MathlibExt.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.NormNum

open SimpleGraph SimpleGraph.LineTree Matrix Finset
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted

private instance lineAdj {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    DecidableRel G.lineGraph.Adj := fun _ _ => decidable_of_iff' _ lineGraph_adj_iff_exists

-- The line graph of K₄ is the octahedral graph. Use the existing Cayley theorem
-- only for K₄ itself; the regular line-graph formula supplies the factor 24.
example : numSpanningTrees (⊤ : SimpleGraph (Fin 4)).lineGraph = 384 := by
  let K := (⊤ : SimpleGraph (Fin 4))
  have reg : K.IsRegularOfDegree 3 := by intro v; decide +revert +kernel
  have m : Nat.card K.edgeSet = 6 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have orig : numSpanningTrees K = 16 := cayley_formula (by decide : 2 ≤ 4)
  have count := regular_lineGraph_count K connected_top reg
  rw [m, Nat.card_fin, orig] at count
  change numSpanningTrees K.lineGraph = 384; norm_num at count; omega

-- Leaves create a negative integer exponent in the rational formula, not a
-- factor of zero. The four-leaf star gives K₄; a single edge gives a singleton.
example : numSpanningTrees (starGraph (0 : Fin 5)).lineGraph = 16 ∧
    numSpanningTrees (starGraph (0 : Fin 2)).lineGraph = 1 := by
  constructor <;> rw [tree_lineGraph_count _ (isTree_starGraph _)] <;> decide +kernel

-- A genuinely irregular non-tree: the paw consists of a triangle 0-1-2-0
-- with pendant edge 0-3. Its line graph is a diamond. Evaluate the **original**
-- grounded 3x3 conductance matrix, not the line graph or a spanning-tree search.
private def rel (u v : Fin 4) : Prop :=
  u ≠ v ∧ ((u < 3 ∧ v < 3) ∨ u = 0 ∨ v = 0)
private instance : DecidableRel rel := fun u v => by unfold rel; infer_instance
private def paw : SimpleGraph (Fin 4) where
  Adj := rel
  symm := ⟨fun _ _ ⟨n, h⟩ => ⟨n.symm, by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
private instance : DecidableRel paw.Adj := inferInstanceAs (DecidableRel rel)
private def degree4 (v : Fin 4) : ℕ := if v = 0 then 3 else if v = 3 then 1 else 2
private lemma pawDegree : ∀ v, paw.degree v = degree4 v := by decide +kernel
private def loadNat : Sym2 (Fin 4) → ℕ := Sym2.lift
  ⟨fun i j => degree4 i + degree4 j, fun _ _ => add_comm ..⟩
private def weightQ (i j : Fin 4) : ℚ := (degree4 i : ℚ) * degree4 j / (degree4 i + degree4 j)
private def Q : Matrix {v : Fin 4 // v ≠ 0} {v : Fin 4 // v ≠ 0} ℚ := of fun i j =>
  if i.val = j.val then ∑ k ∈ paw.neighborFinset i.val, weightQ i.val k
  else if paw.Adj i.val j.val then -weightQ i.val j.val else 0

example : numSpanningTrees paw.lineGraph = 8 := by
  have conn : paw.Connected := by decide +kernel
  have h := lineGraph_tree_cofactor paw conn 0
  have deg : (∏ i, (paw.degree i : ℝ)^2) = 144 := by
    exact_mod_cast (by decide +kernel : (∏ i, paw.degree i ^ 2) = 144)
  have endp (e : paw.edgeSet) :
      endLoad (fun i => (paw.degree i : ℝ)) e.val = (loadNat e.val : ℝ) := by
    obtain ⟨⟨i, j⟩, _⟩ := e
    change (paw.degree i : ℝ) + paw.degree j = ((degree4 i + degree4 j : ℕ) : ℝ)
    simp [pawDegree]
  have scale : (∏ e : paw.edgeSet, endLoad (fun i => (paw.degree i : ℝ)) e.val) = 400 := by
    simp_rw [endp]; exact_mod_cast (by decide +kernel : (∏ e : paw.edgeSet, loadNat e.val) = 400)
  have weights (i j : Fin 4) :
      seriesWeight (fun i => (paw.degree i : ℝ)) s(i, j) = weightQ i j := by
    simp [seriesWeight, weightQ, Sym2.lift_mk, pawDegree]
  have detQ : Q.det = 72 / 25 := by
    rw [← det_submatrix_equiv_self (finSuccAboveEquiv (0 : Fin 4)), det_fin_three]; decide +kernel
  have eq : (of fun (i j : {v : Fin 4 // v ≠ 0}) => if i.val = j.val then
      ∑ k ∈ paw.neighborFinset i.val, seriesWeight (fun v => (paw.degree v : ℝ)) s(i.val, k)
      else if paw.Adj i.val j.val then -seriesWeight (fun v => (paw.degree v : ℝ)) s(i.val, j.val)
      else 0) = Q.map (Rat.castHom ℝ) := by
    ext i j; simp only [Q, Matrix.map_apply, Matrix.of_apply, weights]
    split_ifs <;> simp
  have castDet : (Q.map (Rat.castHom ℝ)).det = (Rat.castHom ℝ) Q.det :=
    ((Rat.castHom ℝ).map_det Q).symm
  rw [deg, scale, eq, castDet, detQ] at h
  norm_num at h; exact_mod_cast (show (numSpanningTrees paw.lineGraph : ℝ) = 8 by linarith)

-- Two degree-three vertices joined by a bridge, with two leaves on each side.
-- Its line graph is two triangles sharing one vertex. Their clique weights are
-- respectively 2 and 3, giving a nonuniform tree mass of 324, versus 9 unweighted.
private def arm (u v : Fin 6) : Prop :=
  (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (u = 1 ∧ (v = 4 ∨ v = 5))
private instance : DecidableRel arm := fun u v => by unfold arm; infer_instance
private abbrev doubleStar := fromRel arm
private def load6 (i : Fin 6) : ℕ := if i = 0 then 6 else if i = 1 then 9 else 1

example : numSpanningTrees doubleStar.lineGraph = 9 ∧
    (∑ᶠ T : {T : doubleStar.lineGraph.Subgraph // IsSpanningTree T},
      ∏ᶠ e ∈ T.val.edgeSet, sharedWeight doubleStar (fun v => load6 v) e) = 324 := by
  have tr : doubleStar.IsTree := isTree_iff_connected_and_card.mpr
    ⟨by decide +kernel, by rw [Nat.card_eq_fintype_card, Nat.card_fin]; decide +kernel⟩
  refine ⟨(tree_lineGraph_count doubleStar tr).trans (by decide +kernel), ?_⟩
  have mass := weighted_tree_lineGraph doubleStar tr (fun v => load6 v)
    (fun v => Nat.cast_pos.mpr ((by decide : ∀ i, 0 < load6 i) v))
  have lhs : (∏ v, (doubleStar.degree v : ℝ) * load6 v) = 486 := by
    exact_mod_cast (by decide +kernel : (∏ v, doubleStar.degree v * load6 v) = 486)
  have rhs : (∏ v, (load6 v : ℝ) ^ doubleStar.degree v) = 157464 := by
    exact_mod_cast (by decide +kernel : (∏ v, load6 v ^ doubleStar.degree v) = 157464)
  rw [lhs, rhs] at mass; linarith
