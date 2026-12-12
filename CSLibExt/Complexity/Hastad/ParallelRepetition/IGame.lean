/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Hastad.ParallelRepetition.Product
public import CSLibExt.Complexity.Hastad.Game
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Indexed projection games as abstract projection games

An indexed game `G : IGame` is the abstract projection game on its edge positions. Under
well-formedness, the product of indexed games is isomorphic to the product of the abstract games,
so collision bounds multiply along `IGame.pow`; the pass count is bounded by the collision value.
-/

@[expose] public section

open Finset

namespace Cslib.Complexity.Hastad.ParallelRepetition

/-- **Collision value under isomorphism.** Given bijections of edges, left labels and right
labels and a left-vertex map `φ` compatible with endpoints and projections (right endpoints
agree exactly when they agree after the edge bijection), `coll_{G₂} f = coll_{G₁} (f ∘ (φ, eA))`. -/
lemma ProjGame.coll_equiv {U1 V1 A1 B1 E1 U2 V2 A2 B2 E2 : Type*}
    [Fintype E1] [DecidableEq V1] [Fintype A1] [DecidableEq B1] [Fintype B1]
    [Fintype E2] [DecidableEq V2] [Fintype A2] [DecidableEq B2] [Fintype B2]
    (G1 : ProjGame U1 V1 A1 B1 E1) (G2 : ProjGame U2 V2 A2 B2 E2)
    (eE : E1 ≃ E2) (eA : A1 ≃ A2) (eB : B1 ≃ B2) (φ : U1 → U2)
    (hU : ∀ e, G2.eu (eE e) = φ (G1.eu e))
    (hV : ∀ e e', G2.ev (eE e) = G2.ev (eE e') ↔ G1.ev e = G1.ev e')
    (hP : ∀ e a, G2.proj (eE e) (eA a) = eB (G1.proj e a)) (f : U2 → A2 → ℝ) :
    G2.coll f = G1.coll (fun u a => f (φ u) (eA a)) := by
  have hdeg : ∀ e0, G2.deg (G2.ev (eE e0)) = G1.deg (G1.ev e0) := by
    intro e0
    unfold ProjGame.deg
    rw [← eE.sum_comp]
    refine sum_congr rfl fun e _ => ?_
    simp only [hV]
  have hop : ∀ e0 b, G2.op f (G2.ev (eE e0)) (eB b) =
      G1.op (fun u a => f (φ u) (eA a)) (G1.ev e0) b := by
    intro e0 b
    rw [ProjGame.op_eq, ProjGame.op_eq, ← eE.sum_comp]
    refine sum_congr rfl fun e _ => ?_
    rw [← eA.sum_comp]
    refine sum_congr rfl fun a _ => ?_
    simp only [hV, hP, hU, hdeg, eB.apply_eq_iff_eq]
  unfold ProjGame.coll
  rw [Fintype.card_congr eE.symm, ← eE.sum_comp]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rw [← eB.sum_comp]
  refine sum_congr rfl fun b _ => ?_
  rw [hop]

end Cslib.Complexity.Hastad.ParallelRepetition

namespace Cslib.Complexity.Hastad

open ParallelRepetition

namespace IGame

/-- **Abstract game of an indexed game.** Edges are the positions `i` of the edge list, with
endpoints and projection read from the `i`-th edge `(u, v, π)`. -/
def toPG (G : IGame) : ProjGame ℕ ℕ (Fin G.LA) (Fin G.LB) (Fin G.edges.length) where
  eu i := (G.edges.get i).1
  ev i := (G.edges.get i).2.1
  proj i := (G.edges.get i).2.2

private lemma length_filter_eq_sum {α : Type*} (l : List α) (p : α → Bool) :
    ((l.filter p).length : ℝ) = ∑ i : Fin l.length, if p (l.get i) then (1 : ℝ) else 0 := by
  simp only [List.get_eq_getElem]
  rw [Fin.sum_univ_fun_getElem l (fun x => if p x then (1 : ℝ) else 0)]
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
    split_ifs <;> simp [add_comm]

/-- The pass count of an indexed game equals the pass count of its abstract game. -/
lemma passCount_eq (G : IGame) (σ : ℕ → Fin G.LA) (τ : ℕ → Fin G.LB) :
    (G.passCount σ τ : ℝ) = G.toPG.pass σ τ := by
  unfold passCount ProjGame.pass
  rw [length_filter_eq_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [passes, toPG, decide_eq_true_eq]
  split_ifs <;> simp_all

/-- An indexed game of value at most `v` gives an abstract game of value at most `v`. -/
lemma valLe_of_valueAtMost {G : IGame} {v : ℝ} (h : G.ValueAtMost v) : G.toPG.ValLe v := by
  intro σ τ
  rw [← passCount_eq, Fintype.card_fin]
  exact h σ τ

private lemma length_flatMap_map {α β γ : Type*} (l : List α) (l' : List β) (g : α → β → γ) :
    (l.flatMap fun x => l'.map (g x)).length = l.length * l'.length := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, ih, Nat.succ_mul, add_comm]

private lemma getElem_flatMap_map {α β γ : Type*} (l : List α) (l' : List β) (g : α → β → γ)
    (i j : ℕ) (hi : i < l.length) (hj : j < l'.length)
    (h : j + l'.length * i < (l.flatMap fun x => l'.map (g x)).length) :
    (l.flatMap fun x => l'.map (g x))[j + l'.length * i] = g l[i] l'[j] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, mul_zero, add_zero]
      rw [List.getElem_append_left (by simpa using hj)]
      simp
    | succ i =>
      simp only [List.flatMap_cons]
      have hi' : i < l.length := by simpa using hi
      have h2 : j + l'.length * i < (l.flatMap fun x => l'.map (g x)).length := by
        rw [length_flatMap_map, Nat.mul_comm l.length]
        have := Nat.mul_le_mul_left l'.length (Nat.succ_le_of_lt hi')
        rw [Nat.mul_succ] at this
        omega
      rw [List.getElem_append_right (by simp only [List.length_map]; rw [Nat.mul_succ]; omega)]
      have hidx : j + l'.length * (i + 1) - (l'.map (g x)).length = j + l'.length * i := by
        simp [Nat.mul_succ]; omega
      simp only [hidx, List.getElem_cons_succ]
      exact ih i hi' h2

private lemma length_prod (G H : IGame) :
    (G.prod H).edges.length = G.edges.length * H.edges.length :=
  length_flatMap_map _ _ _

/-- Edge index equivalence for the product of indexed games. -/
private def prodEdgeEquiv (G H : IGame) :
    Fin G.edges.length × Fin H.edges.length ≃ Fin (G.prod H).edges.length :=
  finProdFinEquiv.trans (finCongr (length_prod G H).symm)

private lemma prod_edges_get (G H : IGame) (i : Fin G.edges.length) (j : Fin H.edges.length) :
    (G.prod H).edges.get (prodEdgeEquiv G H (i, j)) =
      ((H.edges.get j).1 + H.nU * (G.edges.get i).1,
        (H.edges.get j).2.1 + H.nV * (G.edges.get i).2.1,
        prodProj (G.edges.get i).2.2 (H.edges.get j).2.2) := by
  simp only [List.get_eq_getElem, prodEdgeEquiv, Equiv.trans_apply, finCongr_apply,
    Fin.val_cast, finProdFinEquiv_apply_val]
  exact getElem_flatMap_map G.edges H.edges _ i j i.2 j.2 _

private lemma enc_inj {n a b a' b' : ℕ} (ha : a < n) (ha' : a' < n) (h : a + n * b = a' + n * b') :
    a = a' ∧ b = b' := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) ha
  have h1 := congrArg (· % n) h
  have h2 := congrArg (· / n) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at h1
  simp only [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt ha',
    zero_add] at h2
  exact ⟨h1, h2⟩

/-- **Collision bound `c`.** Every fractional assignment `f` (nonnegative, with
`∑ a, f u a ≤ 1` for every `u`) of the abstract game of `G` has collision value at most `c`. -/
def CollLe (G : IGame) (c : ℝ) : Prop :=
  ∀ f : ℕ → Fin G.LA → ℝ, (∀ u a, 0 ≤ f u a) → (∀ u, ∑ a, f u a ≤ 1) → G.toPG.coll f ≤ c

/-- For well-formed `H`, the collision value of `G.prod H` equals that of the product of the
abstract games, with vertices and labels decoded by `(u, u') ↦ u' + H.nU * u` and
`finProdFinEquiv`. -/
lemma coll_prod_eq (G H : IGame) (hH : H.WellFormed) (f : ℕ → Fin (G.LA * H.LA) → ℝ) :
    (G.prod H).toPG.coll f = (G.toPG.prod H.toPG).coll
      (fun p a => f (p.2 + H.nU * p.1) (finProdFinEquiv a)) := by
  refine ProjGame.coll_equiv (G.toPG.prod H.toPG) (G.prod H).toPG (prodEdgeEquiv G H)
    finProdFinEquiv finProdFinEquiv (fun p => p.2 + H.nU * p.1) ?_ ?_ ?_ f
  · rintro ⟨i, j⟩
    simp only [toPG, prod_edges_get]
    rfl
  · rintro ⟨i, j⟩ ⟨i', j'⟩
    simp only [toPG, prod_edges_get, ProjGame.prod, Prod.mk.injEq]
    have hj := (hH _ (List.get_mem H.edges j)).2
    have hj' := (hH _ (List.get_mem H.edges j')).2
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := enc_inj hj hj' h
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
  · rintro ⟨i, j⟩ a
    simp only [toPG, prod_edges_get, ProjGame.prod, prodProj]
    erw [Equiv.symm_apply_apply]
    rfl

/-- **Multiplicative step for indexed games.** If `H` is well formed with collision bound
`c > 0` and `G` has value at most `v ∈ [0, 1]`, then `G.prod H` has collision bound
`(1 - (1 - v) ^ 2 / 16) * c`. -/
lemma collLe_prod (G H : IGame) (hH : H.WellFormed) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hval : G.ValueAtMost v) {c : ℝ} (hc : 0 < c) (hHc : H.CollLe c) :
    (G.prod H).CollLe ((1 - (1 - v) ^ 2 / 16) * c) := by
  intro f hf0 hf1
  refine (le_of_eq (coll_prod_eq G H hH f)).trans ?_
  refine ProjGame.coll_prod_le G.toPG H.toPG hv0 hv1 (valLe_of_valueAtMost hval) hc hHc _
    (fun p a => hf0 _ _) (fun p => ?_)
  rw [finProdFinEquiv.sum_comp (fun a => f (p.2 + H.nU * p.1) a)]
  exact hf1 _

/-- Products of well-formed games are well formed. -/
lemma wellFormed_prod {G H : IGame} (hG : G.WellFormed) (hH : H.WellFormed) :
    (G.prod H).WellFormed := by
  intro e he
  have he' : (e : ℕ × ℕ × (Fin (G.LA * H.LA) → Fin (G.LB * H.LB))) ∈
      G.edges.flatMap fun e => H.edges.map fun f =>
      (f.1 + H.nU * e.1, f.2.1 + H.nV * e.2.1, prodProj e.2.2 f.2.2) := he
  obtain ⟨e1, he1, he2⟩ := List.mem_flatMap.mp he'
  obtain ⟨e2, he2', rfl⟩ := List.mem_map.mp he2
  obtain ⟨hu, hv⟩ := hG e1 he1
  obtain ⟨hu', hv'⟩ := hH e2 he2'
  constructor
  · change e2.1 + H.nU * e1.1 < G.nU * H.nU
    have : H.nU * (e1.1 + 1) ≤ H.nU * G.nU := Nat.mul_le_mul_left _ hu
    rw [Nat.mul_succ] at this
    rw [mul_comm G.nU]
    omega
  · change e2.2.1 + H.nV * e1.2.1 < G.nV * H.nV
    have : H.nV * (e1.2.1 + 1) ≤ H.nV * G.nV := Nat.mul_le_mul_left _ hv
    rw [Nat.mul_succ] at this
    rw [mul_comm G.nV]
    omega

/-- Powers of a well-formed game are well formed. -/
lemma wellFormed_pow {G : IGame} (hG : G.WellFormed) (k : ℕ) : (G.pow k).WellFormed := by
  induction k with
  | zero =>
    intro e he
    change (e : ℕ × ℕ × (Fin 1 → Fin 1)) ∈ [((0 : ℕ), (0 : ℕ), (id : Fin 1 → Fin 1))] at he
    replace he := List.mem_singleton.mp he
    have h1 : e.1 = 0 := by rw [he]
    have h2 : e.2.1 = 0 := by rw [he]
    exact ⟨by rw [h1]; exact Nat.one_pos, by rw [h2]; exact Nat.one_pos⟩
  | succ k ih => exact wellFormed_prod hG ih

/-- Every indexed game has collision bound `1`. -/
lemma collLe_one (G : IGame) : G.CollLe 1 := fun _ hf0 hf1 => G.toPG.coll_le_one hf0 hf1

end IGame

end Cslib.Complexity.Hastad

