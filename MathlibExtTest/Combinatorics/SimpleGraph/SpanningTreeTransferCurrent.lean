/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.SpanningTreeTransferCurrent
import MathlibExt.Combinatorics.EndpointMapMultigraph.WeightedDartLaplacian
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix SimpleGraph EndpointMapMultigraph

-- A triangle with unequal conductances. The grounded inverse at 2 is [[8,5],[5,7]]/31.
-- The kernel on 02 and 12 is *not* symmetric: using the wrong edge's conductance
-- transposes its two off-diagonal entries, which a determinant-only test would miss.
private abbrev G := (⊤ : SimpleGraph (Fin 3))
private def c (e : Sym2 (Fin 3)) : ℝ := if e = s(0, 2) then 2 else if e = s(1, 2) then 3 else 5
private lemma positive (e) : 0 < c e := by unfold c; split_ifs <;> norm_num
private abbrev U := {x : Fin 3 // x ≠ 2}
private def a : U := ⟨0, by decide⟩
private def b : U := ⟨1, by decide⟩
private lemma casesU : ∀ x : U, x = a ∨ x = b := by decide +kernel
private lemma sumU (h : U → ℝ) : ∑ i, h i = h a + h b := by
  rw [show (Finset.univ : Finset U) = {a, b} from by decide, Finset.sum_pair (by decide : a ≠ b)]

private noncomputable abbrev L : Matrix U U ℝ :=
  (laplacian (fun d : G.Dart => d.fst) (fun d => d.snd) (fun d => c d.edge / 2)).submatrix
    Subtype.val Subtype.val
private noncomputable def J (x y : U) : ℝ := if x = y then (if x = a then 8 else 7) / 31 else 5 / 31

private lemma invL : L⁻¹ = (Matrix.of J) := by
  apply Matrix.inv_eq_right_inv; ext x y; rw [Matrix.mul_apply, sumU]
  have n0 : ({0}ᶜ : Finset (Fin 3)) = {1, 2} := by decide
  have n1 : ({1}ᶜ : Finset (Fin 3)) = {0, 2} := by decide
  have lap (i j : U) : L i j = if i.val = j.val then ∑ y ∈ G.neighborFinset i.val, c s(i.val, y)
      else if G.Adj i.val j.val then -c s(i.val, j.val) else 0 :=
    laplacian_dart_apply G c i.val j.val
  simp only [lap]
  rcases casesU x with rfl | rfl <;> rcases casesU y with rfl | rfl <;>
    norm_num [Matrix.one_apply, J, a, b,
      n0, n1, Finset.sum_insert, c, Sym2.eq_iff, Subtype.ext_iff, Fin.isValue]

private def d (x y : Fin 3) (h : x ≠ y) : G.Dart := ⟨(x, y), h⟩
private def e : Fin 2 → G.Dart := ![d 0 2 (by decide), d 1 2 (by decide)]
private lemma distinct : Function.Injective (fun i => (e i).edge) := by
  change ∀ i j, (e i).edge = (e j).edge → i = j; decide +kernel

private def voltage {ι : Type*} (ds : ι → G.Dart) (x : U) (i : ι) : ℝ :=
  orientedIncidence (fun t : G.Dart => t.fst) (fun t => t.snd) x.val (ds i)

private lemma compute {ι : Type*} [Fintype ι] [DecidableEq ι] (ds : ι → G.Dart) (i j : ι) :
    G.transferCurrentMatrix c 2 ds i j =
      ((voltage ds a i * J a a + voltage ds b i * J b a) * voltage ds a j +
       (voltage ds a i * J a b + voltage ds b i * J b b) * voltage ds b j) * c (ds j).edge := by
  let B : Matrix U ι ℝ := voltage ds
  change (Bᵀ * L⁻¹ * (B * diagonal (fun i => c (ds i).edge))) i j = _
  rw [invL, ← Matrix.mul_assoc, Matrix.mul_diagonal]; simp only [Matrix.mul_apply, sumU]; rfl

private lemma kernel : G.transferCurrentMatrix c 2 e = !![16/31, 15/31; 10/31, 21/31] := by
  ext i j; rw [compute]; fin_cases i <;> fin_cases j <;>
    norm_num [voltage, J, a, b, e, d, orientedIncidence_apply, c, Sym2.eq_iff, Dart.edge,
      Subtype.ext_iff]

-- Of the three spanning trees, the one containing both marked edges has weight 2·3.
example : G.spanningTreeEventProb c (fun T => ∀ i, (e i).edge ∈ T.edgeSet) = 6/31 := by
  rw [spanningTree_all_edges_div G 2 c connected_top (fun f _ => positive f) e distinct,
    kernel, Matrix.det_fin_two_of]; norm_num

-- Requiring edge 02 but excluding edge 12 selects the tree of weight 2·5.
example : G.spanningTreeEventProb c (fun T => ∀ i, (e i).edge ∈ T.edgeSet ↔ i ∈ ({0} : Finset _)) =
    10/31 := by
  rw [spanningTree_pattern_div G 2 c connected_top (fun f _ => positive f) e distinct {0},
    kernel, Matrix.det_fin_two]; norm_num [Matrix.one_apply]

-- Nonzero transfer current gives strict negative correlation in the weighted law.
example : G.spanningTreeEventProb c (fun T => ∀ i, (e i).edge ∈ T.edgeSet) <
    G.spanningTreeEventProb c (fun T => (e 0).edge ∈ T.edgeSet) *
    G.spanningTreeEventProb c (fun T => (e 1).edge ∈ T.edgeSet) := by
  have h := G.spanningTree_two_edges_neg_corr 2 c connected_top (fun f _ => positive f) e distinct
  apply h.1.lt_of_ne; intro eq; have zero := h.2.mp eq; rw [kernel] at zero; norm_num at zero

-- All three edges are now marked. Their transfer matrix is singular (the edges form a
-- cycle), while the three-row pattern retaining 02 and 01 has strictly positive probability.
private def allE : Fin 3 → G.Dart := ![d 0 2 (by decide), d 1 2 (by decide), d 0 1 (by decide)]
private lemma all_distinct : Function.Injective (fun i => (allE i).edge) := by
  change ∀ i j, (allE i).edge = (allE j).edge → i = j; decide +kernel

private lemma all_kernel : G.transferCurrentMatrix c 2 allE =
    !![16/31, 15/31, 15/31; 10/31, 21/31, -10/31; 6/31, -6/31, 25/31] := by
  ext i j; rw [compute]; fin_cases i <;> fin_cases j <;>
    norm_num [voltage, J, a, b, allE, d, orientedIncidence_apply, c, Sym2.eq_iff, Dart.edge,
      Subtype.ext_iff]

example : G.spanningTreeEventProb c (fun T => ∀ i, (allE i).edge ∈ T.edgeSet) = 0 := by
  rw [spanningTree_all_edges_div G 2 c connected_top (fun f _ => positive f) allE all_distinct,
    all_kernel, Matrix.det_fin_three]; norm_num

example : G.spanningTreeEventProb c (fun T => ∀ i, (allE i).edge ∈ T.edgeSet ↔ i ≠ 1) = 10/31 := by
  have same (i : Fin 3) : i ≠ 1 ↔ i ∈ ({0, 2} : Finset _) := by decide +revert
  simp_rw [same]; rw [spanningTree_pattern_div G 2 c connected_top (fun f _ => positive f)
    allE all_distinct {0, 2}, all_kernel, Matrix.det_fin_three]; norm_num [Matrix.one_apply]
