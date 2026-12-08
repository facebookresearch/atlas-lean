/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.DuplicationHistoryLikelihood
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Two independent cherries with unequal likelihoods and endpoint ties -/

namespace Domains.Biology.ComputationalBiology.DMC.Tests

private abbrev V := Fin 4
private abbrev l (x : V) := Live.singleton x
private abbrev t (x : V) := FreeMagma.of x
private abbrev obs : Observation V :=
  ⟨[0, 1, 2, 3], by decide, by intro x; fin_cases x <;> decide⟩
private abbrev forest : List (FreeMagma V) := [t 0 * t 1, t 2 * t 3]

private def graph : SimpleGraph V where
  Adj x y := (x = 0 ∧ (y = 2 ∨ y = 3)) ∨ (y = 0 ∧ (x = 2 ∨ x = 3))
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro x; fin_cases x <;> decide⟩

private def joinRightFirst : History obs forest := by
  let h : Run obs.vertices [l 0, l 1, l 2, l 3] := .start
  let k := h.join (l 2) (l 3) (rest := [l 0, l 1])
    (List.perm_append_comm (l₁ := [l 0, l 1]) (l₂ := [l 2, l 3])) true
  let m := k.join (l 0) (l 1) (rest := [(l 2).join (l 3) true])
    (List.perm_append_comm (l₁ := [(l 2).join (l 3) true]) (l₂ := [l 0, l 1])) true
  exact ⟨_, m, rfl⟩

private def joinLeftFirst : History obs forest := by
  let h : Run obs.vertices [l 0, l 1, l 2, l 3] := .start
  let k := h.join (l 0) (l 1) (rest := [l 2, l 3]) (.refl _) false
  let m := k.join (l 2) (l 3) (rest := [(l 0).join (l 1) false])
    (List.perm_append_comm (l₁ := [(l 0).join (l 1) false]) (l₂ := [l 2, l 3])) false
  exact ⟨_, m.reorder (.swap _ _ []), rfl⟩

example : (joinRightFirst.final.map Live.label, joinLeftFirst.final.map Live.label) =
    ([0, 2], [1, 3]) := rfl

private theorem cross_single (x y : V) : Cross graph (t x) (t y) ↔ graph.Adj x y := by
  simp [Cross, leaves]

private theorem cross_right (a b c : FreeMagma V) :
    Cross graph a (b * c) ↔ Cross graph a b ∨ Cross graph a c := by
  rw [cross_comm graph a (b * c), cross_join, cross_comm graph b a, cross_comm graph c a]

private theorem seed_edge_at_roots (h : History obs forest) :
    (h.seed graph).Adj (h.survivors 0) (h.survivors 1) := by
  have tree (i : Fin forest.length) :
      (h.final.map Live.tree).get (Fin.cast (congrArg List.length h.roots.symm) i) =
        forest.get i := List.getElem_of_eq h.roots _
  constructor
  · exact h.survivors.injective.ne (by decide)
  · simp only [Equiv.symm_apply_apply, tree]
    exact ⟨0, Or.inl rfl, 2, Or.inl rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩

/- The root slots refer to different surviving labels after the two contraction orders. -/
example : (joinRightFirst.seed graph).Adj ⟨0, by decide⟩ ⟨2, by decide⟩ := by
  exact seed_edge_at_roots joinRightFirst

example : (joinLeftFirst.seed graph).Adj ⟨1, by decide⟩ ⟨3, by decide⟩ := by
  exact seed_edge_at_roots joinLeftFirst

example : joinRightFirst.survivors.symm ⟨0, by decide⟩ = 0 ∧
    joinRightFirst.survivors.symm ⟨2, by decide⟩ = 1 ∧
    joinLeftFirst.survivors.symm ⟨1, by decide⟩ = 0 ∧
    joinLeftFirst.survivors.symm ⟨3, by decide⟩ = 1 := by
  refine ⟨(Equiv.symm_apply_eq _).2 rfl, (Equiv.symm_apply_eq _).2 rfl,
    (Equiv.symm_apply_eq _).2 rfl, (Equiv.symm_apply_eq _).2 rfl⟩

/- The cross-product clause also applies to real weights outside the probability square. -/
example (p pc : ℝ) :
    joinRightFirst.likelihood graph p pc * ((1 - p) / 2) ^ joinLeftFirst.loss graph =
    joinLeftFirst.likelihood graph p pc * ((1 - p) / 2) ^ joinRightFirst.loss graph :=
  (compatible_histories graph joinRightFirst joinLeftFirst (p := p) (pc := pc)).2.2.2.1

private theorem right_steps : joinRightFirst.run.steps =
    [⟨t 2, t 3, [t 0, t 1]⟩, ⟨t 0, t 1, [t 2 * t 3]⟩] := rfl

private theorem left_steps : joinLeftFirst.run.steps =
    [⟨t 0, t 1, [t 2, t 3]⟩, ⟨t 2, t 3, [t 0 * t 1]⟩] := rfl

private theorem right_counts :
    ((joinRightFirst.run.steps.map (Cherry.delta graph)).sum,
     (joinRightFirst.run.steps.map (Cherry.alpha graph)).sum,
     joinRightFirst.loss graph) = (0, 1, 1) := by
  classical
  simp only [History.loss, right_steps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [Cherry.alpha, Cherry.beta, Cherry.delta, List.filter_cons, List.filter_nil,
    cross_right, cross_single]
  norm_num [graph, Fin.reduceFinMk]

private theorem left_counts :
    ((joinLeftFirst.run.steps.map (Cherry.delta graph)).sum,
     (joinLeftFirst.run.steps.map (Cherry.alpha graph)).sum,
     joinLeftFirst.loss graph) = (0, 1, 2) := by
  classical
  simp only [History.loss, left_steps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [Cherry.alpha, Cherry.beta, Cherry.delta, List.filter_cons, List.filter_nil,
    cross_right, cross_single]
  norm_num [graph, Fin.reduceFinMk]

private theorem masses (p pc : ℝ) :
    joinRightFirst.likelihood graph p pc = (1 - pc) ^ 2 * p * ((1 - p) / 2) ∧
    joinLeftFirst.likelihood graph p pc = (1 - pc) ^ 2 * p * ((1 - p) / 2) ^ 2 := by
  obtain ⟨d, a, b⟩ := Prod.ext_iff.mp right_counts |>.imp_right Prod.ext_iff.mp
  obtain ⟨d', a', b'⟩ := Prod.ext_iff.mp left_counts |>.imp_right Prod.ext_iff.mp
  have nr : joinRightFirst.run.steps.length = 2 := rfl
  have nl : joinLeftFirst.run.steps.length = 2 := rfl
  dsimp only at d a b d' a' b'
  simp [History.likelihood_eq, History.common, d, a, b, d', a', b', nr, nl]

example : joinRightFirst.likelihood graph (1 / 2) (1 / 2) = 1 / 32 ∧
    joinLeftFirst.likelihood graph (1 / 2) (1 / 2) = 1 / 128 ∧
    joinRightFirst.likelihood graph (1 / 2) (1 / 2) /
      joinLeftFirst.likelihood graph (1 / 2) (1 / 2) = 4 := by
  norm_num [(masses _ _).1, (masses _ _).2]

example : joinRightFirst.loss graph < joinLeftFirst.loss graph ∧
    joinRightFirst.likelihood graph 0 (1 / 2) = 0 ∧ joinLeftFirst.likelihood graph 0 (1 / 2) = 0 ∧
    joinRightFirst.likelihood graph (1 / 2) 1 = 0 ∧ joinLeftFirst.likelihood graph (1 / 2) 1 = 0 ∧
    joinRightFirst.likelihood graph 1 (1 / 2) = 0 ∧
      joinLeftFirst.likelihood graph 1 (1 / 2) = 0 := by
  have a := congrArg (fun x : ℕ × ℕ × ℕ => x.2.2) right_counts
  have b := congrArg (fun x : ℕ × ℕ × ℕ => x.2.2) left_counts
  change joinRightFirst.loss graph = 1 at a
  change joinLeftFirst.loss graph = 2 at b
  norm_num [a, b, (masses _ _).1, (masses _ _).2]

/- With no duplications, even both corner parameters give mass one. -/
example (p pc : ℝ) :
    let h : History obs (obs.vertices.map (fun x => t x)) :=
      ⟨_, .start, by rfl⟩
    h.likelihood graph p pc = 1 := by
  exact History.likelihood_empty _ _ _ _ rfl

/- When the siblings themselves are joined, neither endpoint counts as a loss. -/
example : let c : Cherry V := ⟨t 0, t 2, []⟩
    c.beta graph = 0 ∧ c.mass graph 1 1 = 1 ∧ c.mass graph 1 0 = 0 := by
  classical
  simp only [Cherry.mass, Cherry.beta, cross_single, List.filter_nil, List.length_nil,
    List.map_nil, List.prod_nil, mul_one]
  norm_num [graph]

/- A single root with a nested cherry needs two contractions although there is only one exposed
cherry at the outset. This instance exercises a nonsingleton child at the second contraction. -/
private def nested : History obs [((t 0 * t 1) * t 2), t 3] := by
  let h : Run obs.vertices [l 0, l 1, l 2, l 3] := .start
  let k := h.join (l 0) (l 1) (rest := [l 2, l 3]) (.refl _) false
  exact ⟨_, k.join ((l 0).join (l 1) false) (l 2) (rest := [l 3]) (.refl _) true, rfl⟩

example : nested.run.steps.map (Cherry.delta graph) = [0, 1] := by
  classical
  have hs : nested.run.steps =
      [⟨t 0, t 1, [t 2, t 3]⟩, ⟨t 0 * t 1, t 2, [t 3]⟩] := rfl
  simp only [hs, List.map_cons, List.map_nil, Cherry.delta, cross_join, cross_single]
  norm_num [graph]

/- A repeated label cannot stand in for the missing observed vertex. -/
example : ¬ Nonempty (History obs [t 0, t 1, t 2, t 2]) := by
  rw [history_nonempty_iff]
  intro p
  have hm := p.mem_iff.mpr (obs.covers 3)
  simp [leafList, t] at hm

end Domains.Biology.ComputationalBiology.DMC.Tests
