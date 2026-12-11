/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.OSSS
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace StatMech.OSSS.DecisionTree

open Finset
open scoped BigOperators

private def scan {E : Type*} : List (E × Bool) → DecisionTree E
  | [] => .leaf true
  | (e,b)::l => if b then .node e (scan l) (.leaf false) else .node e (.leaf false) (scan l)
private lemma scan_spec {E : Type*} [DecidableEq E] (l : List (E × Bool)) (x : E → Bool) :
    ((scan l).eval x = true ↔ ∀ p ∈ l, x p.1=p.2) ∧ ((scan l).queried x).card ≤ l.length := by
  induction l with
  | nil => simp [scan,eval,queried]
  | cons p l ih =>
    obtain ⟨e,b⟩ := p
    have le := card_insert_le e ((scan l).queried x)
    cases b <;> cases h : x e <;> simp [scan,eval,queried,h,ih.1] <;> omega
private lemma fixed_run {E : Type*} [DecidableEq E] (T : DecisionTree E) (x y : E → Bool)
    (h : ∀ i ∈ T.queried x, y i = x i) : T.eval y = T.eval x := by
  induction T with
  | leaf b => rfl
  | node i t f ht hf =>
    have e := h i (by simp [queried]); cases b : x i
    · have sub := hf (fun j hj => h j (by simp [queried,b,hj])); simp [eval,e,b,sub]
    · have sub := ht (fun j hj => h j (by simp [queried,b,hj])); simp [eval,e,b,sub]

open Classical in
/-- **Parity-query cost of a binary affine membership test.**
Let $H$ be a surjective linear map from $n$ bits to $k$ bits over the binary field, and fix
a desired output $b$. A deterministic decision tree may adaptively query any parity, that
is, any binary linear functional of its input $x$. There exists a tree deciding $Hx=b$
using at most $d$ distinct parities on every run if and only if $k\le d$. Repeated queries
count once; the result includes $k=0$ and arbitrary right-hand sides.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Propositions 3.11–3.12, pp. 72–73, give Fourier formulas for subspaces and
cosets; Exercises 3.26–3.27, pp. 87–88, concern parity decision trees. The exact adaptive
parity-query cost for membership in the given affine fiber is proved here. -/
theorem affine_parity_query_cost {n k : ℕ}
    (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)) (onto : Function.Surjective H)
    (b : Fin k → ZMod 2) (d : ℕ) :
    let E := (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2
    let answer := fun (x : Fin n → ZMod 2) (L : E) => decide (L x = 1)
    (∃ T : DecisionTree E, (∀ x, T.eval (answer x) = decide (H x = b)) ∧
      ∀ x, (T.queried (answer x)).card ≤ d) ↔ k ≤ d := by
  classical
  intro E answer
  have bit {u v : ZMod 2} : decide (u=1) = decide (v=1) ↔ u=v := by
    have z (x : ZMod 2) : x=0 ∨ x=1 := by revert x; decide
    rcases z u with rfl|rfl <;> rcases z v with rfl|rfl <;> decide
  constructor
  · rintro ⟨T,ok,cost⟩; choose rep hr using onto
    let o := rep b; let J := T.queried (answer o)
    let key (y : Fin k → ZMod 2) (L : J) := L.val (rep y)
    have inj : Function.Injective key := by
      intro y z eq; let p := o + rep y - rep z
      have follows : T.eval (answer p) = T.eval (answer o) := fixed_run _ _ _ fun L h => by
        have equal := congrFun eq (⟨L,h⟩ : J); change L (rep y) = L (rep z) at equal
        dsimp [answer,p]; simp [map_sub,map_add,equal]
      rw [ok,ok,hr] at follows
      have image : H p = b := of_decide_eq_true (by simpa [o,hr] using follows)
      have e : b + y - z = b := by simpa [p,o,hr] using image
      exact sub_eq_zero.mp (by simpa [add_sub_assoc] using e)
    have size := Fintype.card_le_of_injective key inj
    simp only [Fintype.card_fun,ZMod.card,Fintype.card_fin,Fintype.card_coe] at size
    exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp size).trans (cost o)
  · intro enough
    let row (i : Fin k) : E := (LinearMap.proj i).comp H
    let l := List.ofFn (fun i => (row i,decide (b i=1)))
    refine ⟨scan l,?_,fun x => (scan_spec l _).2.trans (by simpa [l] using enough)⟩
    intro x; apply Bool.eq_iff_iff.mpr
    rw [(scan_spec l _).1,decide_eq_true_eq]
    constructor
    · intro all; ext i; apply bit.mp
      exact all _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    · intro eq p hp; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
      change decide (H x i = 1) = decide (b i = 1)
      rw [eq]

end StatMech.OSSS.DecisionTree
