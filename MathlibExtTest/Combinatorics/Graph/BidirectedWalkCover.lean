/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.BidirectedWalkCover
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum

/-!
# Tests for walk covers of a bidirected graph and its imbalance

The counterexample to the printed form of Schmidt and Alanko's Lemma 9: a normal node with two
arcs at `v⊕` has imbalance `2`, and a unique walk cover with one walk starting and one walk ending
there. A walk through a self-complemental node, entering and leaving it by `⊙`, which alone covers
a graph of imbalance `2`. A list of steps that leaves a normal node by the sign it entered by,
which is no walk.
-/

namespace BidirectedGraph

open Finset

/-- The incidence counts with decidable filters, for evaluation. -/
private theorem degreeWithin_univ {V E : Type*} [Fintype E] [DecidableEq V]
    (f g : E → V × SignType) (x : V × SignType) :
    EndpointMapMultigraph.degreeWithin f g univ x = #{e | f e = x} + #{e | g e = x} := by
  unfold EndpointMapMultigraph.degreeWithin
  congr

/-- Two arcs leave the normal node `0` at `0⊕`: arc `0` to `1⊖` and arc `1` to `2⊖`. All three
nodes are normal. -/
def twoOut : BidirectedGraph (Fin 3) (Fin 2) where
  selfComplemental _ := false
  fst _ := (0, 1)
  snd e := (if e = 0 then 1 else 2, -1)
  fst_sign_eq_zero_iff := by decide
  snd_sign_eq_zero_iff := by decide

/-- The set of two walks made of arc `0` traversed away from node `0` and arc `1` traversed
towards node `0`. -/
def twoOutCover : Finset (List (Fin 2 × Bool)) := {[(0, true)], [(1, false)]}

/-- `twoOutCover` is a unique walk cover of `twoOut`. -/
example : twoOut.IsUniqueWalkCover twoOutCover := by
  unfold IsUniqueWalkCover IsWalk
  decide

/-- The imbalances of `twoOut`: `2` at node `0` and `-1` at nodes `1` and `2`; their absolute
values add up to `4`. -/
example : twoOut.imbalance 0 = 2 ∧ twoOut.imbalance 1 = -1 ∧ twoOut.imbalance 2 = -1 ∧
    ∑ v, |twoOut.imbalance v| = 4 := by
  simp only [imbalance, twoOut, degreeWithin_univ, Fin.sum_univ_three]
  decide

/-- The counterexample to Lemma 9 as printed ("at least `|imbalance v|` walks start in `v`, or at
least `|imbalance v|` walks end in `v`"): node `0` of `twoOut` has imbalance `2`, while exactly one
walk of the unique walk cover `twoOutCover` starts there and exactly one ends there. -/
example : twoOut.imbalance 0 = 2 ∧
    #{W ∈ twoOutCover | W.head?.map (fun s => (twoOut.traverse s).1.1) = some 0} = 1 ∧
    #{W ∈ twoOutCover | W.getLast?.map (fun s => (twoOut.traverse s).2.1) = some 0} = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [imbalance, twoOut, degreeWithin_univ]
    decide
  · simp [twoOutCover, twoOut, traverse, filter_insert]
  · simp [twoOutCover, twoOut, traverse, filter_insert, filter_singleton]

/-- `walkCover_imbalance` on `twoOut`: its imbalance is even, and every unique walk cover has at
least `2` walks starting or ending at node `0` and at least `4 / 2 = 2` walks, a bound that
`twoOutCover` attains. -/
example : Even (∑ v, |twoOut.imbalance v|) ∧
    (∀ C, twoOut.IsUniqueWalkCover C →
      2 ≤ #{W ∈ C | W.head?.map (fun s => (twoOut.traverse s).1.1) = some 0} +
        #{W ∈ C | W.getLast?.map (fun s => (twoOut.traverse s).2.1) = some 0} ∧
      2 ≤ #C) ∧ #twoOutCover = 2 := by
  have h0 : twoOut.imbalance 0 = 2 := by
    simp only [imbalance, twoOut, degreeWithin_univ]
    decide
  have hsum : ∑ v, |twoOut.imbalance v| = 4 := by
    simp only [imbalance, twoOut, degreeWithin_univ, Fin.sum_univ_three]
    decide
  refine ⟨twoOut.walkCover_imbalance.1, fun C hC => ?_, by decide⟩
  obtain ⟨hv, hC2⟩ := twoOut.walkCover_imbalance.2 C hC
  have h := hv 0
  rw [h0, abs_two] at h
  rw [hsum] at hC2
  constructor <;> omega

/-- Node `1` is self-complemental, between the normal nodes `0` and `2`: arc `0` joins `0⊕` to
`1⊙` and arc `1` joins `1⊙` to `2⊖`. -/
def throughDot : BidirectedGraph (Fin 3) (Fin 2) where
  selfComplemental v := v = 1
  fst e := if e = 0 then (0, 1) else (1, 0)
  snd e := if e = 0 then (1, 0) else (2, -1)
  fst_sign_eq_zero_iff := by decide
  snd_sign_eq_zero_iff := by decide

/-- Non-vacuity: the walk that traverses both arcs of `throughDot` forwards, entering and leaving
node `1` by `⊙`, alone is a unique walk cover; the imbalances are `1`, `0` and `-1`, and the bound
`∑ v, |imbalance v| ≤ 2 * #C` of `walkCover_imbalance` holds with equality, `2 = 2 * 1`. -/
example : throughDot.IsUniqueWalkCover {[(0, true), (1, true)]} ∧
    throughDot.imbalance 0 = 1 ∧ throughDot.imbalance 1 = 0 ∧ throughDot.imbalance 2 = -1 ∧
    ∑ v, |throughDot.imbalance v| =
      2 * #({[(0, true), (1, true)]} : Finset (List (Fin 2 × Bool))) := by
  have hC : throughDot.IsUniqueWalkCover {[(0, true), (1, true)]} := by
    unfold IsUniqueWalkCover IsWalk
    decide
  refine ⟨hC, ?_⟩
  simp only [imbalance, throughDot, degreeWithin_univ, Fin.sum_univ_three]
  decide

/-- A walk leaves each normal node it passes through by the opposite sign to the one it entered
by: in a graph of three normal nodes with arcs `0⊕ → 1⊖` and `1⊖ → 2⊕`, traversing both arcs
forwards enters node `1` by `⊖` and leaves it by `⊖`, so it is no walk. -/
example : ¬ (⟨fun _ => false, fun e => if e = 0 then (0, 1) else (1, -1),
    fun e => if e = 0 then (1, -1) else (2, 1), by decide, by decide⟩ :
      BidirectedGraph (Fin 3) (Fin 2)).IsWalk [(0, true), (1, true)] := by
  unfold IsWalk
  decide

end BidirectedGraph
