/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Deterministic
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Protocol

/-- **Small rectangle covers need not give short protocols on a promise.**
Each party has a pair of $d$-bit words. On valid inputs exactly one corresponding pair
agrees; the required output is true if the first pair agrees. The valid inputs are covered
by $4d$ labeled rectangles, each correct on every valid input it contains. Nevertheless
every deterministic binary protocol correct on all valid inputs has depth at least $d$,
regardless of its behavior off the promise. The covering rectangles may overlap.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644),
Chapter 1, Exercise 1.11 (not read; unverified). The explicit lower bound $d$ and the proof
are derived here. -/
theorem promise_cover_separation (d : ℕ) :
    let W := Fin d → Bool
    let valid := fun (x y : W × W) => (x.1=y.1) ↔ (x.2≠y.2)
    (∃ A B : (Fin d × Bool × Bool) → W × W → Prop,
      (∀ x y, valid x y → ∃ j, A j x ∧ B j y) ∧
      ∀ j x y, valid x y → A j x → B j y → (x.1=y.1 ↔ j.2.1=true)) ∧
    ∀ p : Protocol (W × W) (W × W),
      (∀ x y, valid x y → (p.eval x y=true ↔ x.1=y.1)) → d ≤ p.depth := by
  classical
  intro W valid
  let sel (b : Bool) (x : W × W) := if b then x.2 else x.1
  constructor
  · refine ⟨fun j x => sel j.2.1 x j.1=j.2.2,fun j y => sel j.2.1 y j.1≠j.2.2,?_,?_⟩
    · intro x y h; by_cases first : x.1=y.1
      · obtain ⟨i,ne⟩ := Function.ne_iff.mp (h.mp first); exact ⟨(i,true,x.2 i),rfl,ne.symm⟩
      · obtain ⟨i,ne⟩ := Function.ne_iff.mp first; exact ⟨(i,false,x.1 i),rfl,ne.symm⟩
    · rintro ⟨i,b,s⟩ x y h hx hy
      cases b <;> simp only [sel,Bool.false_eq_true,ite_false,ite_true,iff_false,iff_true] at *
      · intro eq; exact hy ((congrFun eq i).symm.trans hx)
      · apply h.mpr; intro eq; exact hy ((congrFun eq i).symm.trans hx)
  intro p ok
  let T (x : W × W) := p.transcript x x
  let E (x : W × W) := p.eval x x
  let encode (x : W × W) : ↑p.leaves × W := (⟨T x,p.transcript_mem_leaves x x⟩,
    if E x then x.2 else x.1)
  have inj : Function.Injective encode := by
    intro x y eq
    have tr : T x=T y := congrArg (fun z : ↑p.leaves × W => z.1.val) eq
    have ev : E x=E y := p.eval_eq_of_transcript_eq tr
    have same := congrArg Prod.snd eq
    change (if E x then x.2 else x.1)=(if E y then y.2 else y.1) at same
    rw [← ev] at same
    have cross : p.eval x y=E x := p.eval_eq_of_transcript_eq (p.transcript_cross tr)
    cases b : E x <;> simp only [b,Bool.false_eq_true,ite_false,ite_true] at same cross
    · apply Prod.ext same; by_contra second
      have good : valid x y := ⟨fun _ => second,fun _ => same⟩
      have := (ok x y good).mpr same; simp_all
    · apply Prod.ext _ same; by_contra first
      have good : valid x y := ⟨fun h => (first h).elim,fun h => (h same).elim⟩
      exact first ((ok x y good).mp cross)
  have card := Fintype.card_le_of_injective encode inj
  simp only [Fintype.card_prod,Fintype.card_coe] at card
  have le : Fintype.card W ≤ p.leaves.card := Nat.le_of_mul_le_mul_right card Fintype.card_pos
  apply (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
  simpa [W,Fintype.card_fun] using le.trans p.card_leaves_le

end MathlibExt.Computability.CommunicationComplexity
