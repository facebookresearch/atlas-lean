/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

-- Inspect the round labels as well as the public game specification.
import all MathlibExt.GraphTheory.CutMatchingGame
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic.NormNum

/-! # Repeating a matching really adds parallel edges -/

open WantedExt.GraphTheory.KhandekarRaoVaziraniCutMatchingGame

private noncomputable abbrev game (T : ℕ) := cutMatchingGame Bool 2 T (by decide) (by decide) le_rfl
private def side : Bisection Bool 2 := ⟨{false}, by decide⟩
private def cut : CutPlayer Bool 2 := fun _ _ ↦ side

-- The cut and the matching are forced on these two vertices. In particular, the edge
-- labelled (r,false) is still present in every later round and has its original ends.
private lemma links {T : ℕ} (ans : MatchingPlayer Bool 2) (t : Fin (T + 1)) (e : ℕ × Bool)
    (u v : Bool) : ((game T).run cut ans t).IsLink e u v ↔
      0 < e.1 ∧ e.1 ≤ t.val ∧ e.2 = false ∧ u ≠ v := by
  induction t using Fin.induction with
  | zero => simp [(game T).initial]; omega
  | succ i ih =>
    have step := (game T).step cut ans i e u v
    dsimp only at step
    rw [step]
    let H := (game T).run cut ans i.castSucc
    let M := ans (i.val + 1) H side
    have hx (x : side.val) : x.val = false := by simpa [side] using x.property
    have hy (x : side.val) : (M x).val = true := by
      have hm := (M x).property
      change (M x).val ∈ ({false} : Finset Bool)ᶜ at hm
      simpa using hm
    change _ ∨ (∃ x : side.val, e = (i.val + 1, x.val) ∧ _) ↔ _
    rw [ih]; simp only [Fin.val_castSucc, Fin.val_succ]
    constructor
    · rintro (hold | ⟨x, he, ends⟩)
      · exact ⟨hold.1, by omega, hold.2.2⟩
      · change (u = x.val ∧ v = (M x).val) ∨ (v = x.val ∧ u = (M x).val) at ends
        rw [hx x, hy x] at ends
        rw [he, hx x]
        exact ⟨by omega, le_rfl, rfl, by rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide⟩
    · rintro ⟨hr, ht, hsrc, huv⟩
      by_cases h : e.1 ≤ i.val
      · exact Or.inl ⟨hr, h, hsrc, huv⟩
      · let x : side.val := ⟨false, by decide⟩
        refine Or.inr ⟨x, Prod.ext (by omega) hsrc, ?_⟩
        change (u = false ∧ v = (M x).val) ∨ (v = false ∧ u = (M x).val)
        rw [hy x]; cases u <;> cases v <;> simp_all

private lemma boundary {T : ℕ} (ans : MatchingPlayer Bool 2) (t : Fin (T + 1)) (b : Bool) :
    {e : ℕ × Bool | ∃ u ∈ ({b} : Finset Bool), ∃ v : Bool, v ∉ ({b} : Finset Bool) ∧
      ((game T).run cut ans t).IsLink e u v}.ncard = t.val := by
  let key (j : ℕ) := (j, false)
  have eqn : {e : ℕ × Bool | ∃ u ∈ ({b} : Finset Bool), ∃ v : Bool, v ∉ ({b} : Finset Bool) ∧
      ((game T).run cut ans t).IsLink e u v} = key '' Set.Icc 1 t.val := by
    ext e; simp only [Set.mem_ofPred_eq, Finset.mem_singleton, links, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨_, rfl, v, _, hr, ht, hx, _⟩; exact ⟨e.1, ⟨hr, ht⟩, Prod.ext rfl hx.symm⟩
    · rintro ⟨j, ⟨hj, ht⟩, rfl⟩
      exact ⟨b, rfl, !b, by cases b <;> decide, hj, ht, rfl, by cases b <;> decide⟩
  rw [eqn, Set.ncard_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), Set.ncard_Icc_nat]
  omega

-- Every nonempty admissible cut is a singleton. Its boundary has t, not one, edges.
private lemma expansion {T : ℕ} (ans : MatchingPlayer Bool 2) (t : Fin (T + 1)) :
    edgeExpansion 2 ((game T).run cut ans t) = t.val := by
  classical
  unfold edgeExpansion
  let small := ((Finset.univ : Finset Bool).powerset.erase ∅).filter (fun S ↦ S.card ≤ 2 / 2)
  have hs : small.Nonempty := ⟨{false}, by decide⟩
  dsimp only
  split
  · rename_i h
    obtain ⟨S, hS, eqn⟩ := Finset.mem_image.mp (Finset.min'_mem _ h)
    have hc : S.card = 1 := by
      change S ∈ small at hS
      have h₁ := (Finset.mem_filter.mp hS).2
      have h₂ := (Finset.mem_erase.mp (Finset.mem_filter.mp hS).1).1
      have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h₂); omega
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hc
    rw [← eqn, boundary ans t b, hc]; simp
  · rename_i h; exact (h (hs.image _)).elim

private noncomputable def response : MatchingPlayer Bool 2 := fun _ _ S ↦
  Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl,
    S.property, Fintype.card_bool])

-- The exact threshold holds against every response, including for zero rounds.
example (T : ℕ) (γ : ℝ) : (game T).Wins cut γ ↔ 0 < γ ∧ γ ≤ T := by
  rw [(game T).wins_iff]; simp only [expansion, Fin.val_last]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h response, fun h _ ↦ h⟩

-- Expansion of the union of matchings does not by itself route it in the input graph.
-- Positive flow between the endpoints of even a single pair requires an input walk.
example (κ : ℝ) : ¬ (game 1).IsRoutedWithCongestion cut response (⊥ : SimpleGraph Bool) κ := by
  intro hr
  obtain ⟨_, routes, _⟩ := ((game 1).routed_iff _ _ _ _).mp hr
  let M := response 1 ((game 1).run cut response 0) side
  let R : Routing (⊥ : SimpleGraph Bool) side M := routes 0
  let x : side.val := ⟨false, by decide⟩
  have outside := (M x).property
  have noWalk (p : (⊥ : SimpleGraph Bool).Walk x.val (M x).val) : False := by
    have e := SimpleGraph.reachable_bot.mp p.reachable
    exact Finset.mem_compl.mp outside (e ▸ x.property)
  have zero : R.paths x = 0 := Finsupp.ext (fun p ↦ (noWalk p).elim)
  have unit := R.unit x
  simp [zero] at unit

-- The totalized cardinal of an infinite set is never used for edges in a game run.
example {V : Type*} [Fintype V] [DecidableEq V] (n T : ℕ) (hc : Fintype.card V = n)
    (he : Even n) (hn : 2 ≤ n) (cut : CutPlayer V n) (ans : MatchingPlayer V n)
    (t : Fin (T + 1)) : ((cutMatchingGame V n T hc he hn).run cut ans t).edgeSet.Finite :=
  history_finite cut ans t.val

namespace FixedPairs

private abbrev V := Bool × Bool
private def input : SimpleGraph V := SimpleGraph.fromRel (fun u v : V ↦ u.1 = v.1)
private def left : Bisection V 4 := ⟨{(false, false), (true, false)}, by decide⟩

-- Both input edges cross the bisection and together supply a feasible aggregate flow.
example : ∀ x : left.val, input.Adj x.val (x.val.1, true) := by
  simp only [input, SimpleGraph.fromRel_adj]; decide

-- Switching the first coordinates gives a different legal matching of the same sides.
private def switched : Matching left where
  toFun x := ⟨(!x.val.1, true), (by decide : ∀ v : left.val, (!v.val.1, true) ∈ left.valᶜ) x⟩
  invFun y := ⟨(!y.val.1, false), (by decide : ∀ v : ↥left.valᶜ, (!v.val.1, false) ∈ left.val) y⟩
  left_inv := by decide
  right_inv := by decide

example : ¬ Nonempty (Routing input left switched) := by
  rintro ⟨R⟩
  let x : left.val := ⟨(false, false), by decide⟩
  have impossible (p : input.Walk x.val (switched x).val) : False := by
    have h := (input.reachable_iff_reflTransGen ..).mp p.reachable
    have keep : ∀ u v, input.Adj u v → u.1 = v.1 := by
      simp only [input, SimpleGraph.fromRel_adj]; decide
    have eq : x.val.1 = (switched x).val.1 := by
      simpa only [Relation.reflTransGen_eq_self] using
        (Relation.ReflTransGen.lift (p := Eq) Prod.fst keep _ _ h)
    exact Bool.false_ne_true eq
  have hz : R.paths x = 0 := Finsupp.ext fun p ↦ (impossible p).elim
  have unit := R.unit x
  simp [hz] at unit

end FixedPairs
