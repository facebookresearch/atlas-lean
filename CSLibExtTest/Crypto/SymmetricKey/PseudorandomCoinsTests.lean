/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.PseudorandomCoins
import Mathlib.Tactic.NormNum

/-! # Tests for the adaptive pseudorandom-coins reduction -/

namespace Cslib.Crypto.PRFTests

open Cslib.Crypto.Framework Cslib.Crypto.PRF Cslib.Probability.PMF Finset

private abbrev Word := {w : List Bool // w.length < 2}
private abbrev Bits (n : ℕ) := Fin n → Bool

private def word (b : Option Bool) : Word := ⟨b.toList, by cases b <;> simp⟩

private def words : Option Bool ≃ Word where
  toFun := word
  invFun w := w.val.head?
  left_inv := by intro b; cases b <;> rfl
  right_inv := by
    rintro ⟨w, h⟩
    cases w with
    | nil => rfl
    | cons b bs =>
      cases bs with
      | nil => rfl
      | cons c cs => simp at h

local instance : Fintype Word := Fintype.ofEquiv (Option Bool) words

-- Append a 1 and then pad with 0: the three inputs are encoded as 10, 01 and 11.
private def code (b : Option Bool) : Bits 2 := fun i => if i = 0 then b.getD true else b.isSome

private theorem code_injective : Function.Injective code := by
  intro a b h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  cases a <;> cases b <;> simp_all [code]

private def pad : Word ↪ Bits 2 := ⟨code ∘ words.symm, code_injective.comp words.symm.injective⟩
private def emptyWord : Word := word none
private def zeroWord : Word := word (some false)

-- The key flips the first bit only; with the zero key the first two encodings are unchanged.
private def toy (k x : Bits 2) : Bits 2 := fun i => if i = 0 then xor (k 0) (x 0) else x i

private theorem run_of_eval {X Y α : Type} (O : X → Y) (c : OracleComp X Y α) (a : α)
    (h : FreeM.evalPMF (fun x => PMF.pure (O x)) c = PMF.pure a) : c.run O = a := by
  rw [OracleComp.evalPMF_pure_comp] at h
  simpa only [PMF.support_pure, Set.singleton_eq_singleton_iff] using congrArg PMF.support h

private def pair (second : Word) (a b : Bool) : OracleComp Word (Bits 1) Bool :=
  .query emptyWord fun u => .query second fun v => .done ((u 0 == a) && (v 0 == b))

private def adaptive : OracleComp Word (Bits 1) Bool :=
  .query emptyWord fun u =>
    .query (if u 0 then zeroWord else emptyWord) fun v => .done (u 0 && !v 0)

private def reduce (c : OracleComp Word (Bits 1) Bool) : OracleComp (Bits 2) (Bits 2) Bool :=
  OracleComp.reindex pad (fun _ y i => y (Fin.castLE (by decide) i)) c

private theorem pair_run (f : Word → Bits 1) (w : Word) (a b : Bool) :
    (pair w a b).run f = ((f emptyWord 0 == a) && (f w 0 == b)) := by
  apply run_of_eval
  simp only [pair, FreeM.evalPMF_liftBind, PMF.pure_bind, FreeM.evalPMF_pure']

private theorem adaptive_run (f : Word → Bits 1) :
    adaptive.run f = (f emptyWord 0 && !f (if f emptyWord 0 then zeroWord else emptyWord) 0) := by
  apply run_of_eval
  simp only [adaptive, FreeM.evalPMF_liftBind, PMF.pure_bind, FreeM.evalPMF_pure']

-- The zero key and requests of lengths 0 and 1 give first bits 1 and 0, not the suffix 0 and 1.
example : (reduce (pair zeroWord true false)).run (toy fun _ => false) = true := by
  rw [reduce, OracleComp.run_reindex, pair_run]
  decide

-- This key gives a first answer of 0; the experiment takes its repeat branch, not the fresh branch.
example : (reduce adaptive).run (toy fun _ => true) = false := by
  rw [reduce, OracleComp.run_reindex, adaptive_run]
  decide

-- For each of the four fixed reply pairs, exactly two of the eight Boolean tables give that pair.
example (a b : Bool) :
    winProb ((LazySampling.lazyRF (pair zeroWord a b) .empty).map Prod.fst) = 1 / 4 := by
  rw [LazySampling.lazyRF_map_fst]
  simp_rw [pair_run]
  rw [winProb_map_uniform]
  have hc : (univ.filter fun f : Word → Bits 1 =>
      ((f emptyWord 0 == a) && (f zeroWord 0 == b)) = true).card = 2 := by
    cases a <;> cases b <;> decide
  have hsize : Fintype.card (Word → Bits 1) = 8 := by decide
  rw [hc, hsize]
  norm_num

-- A second call at the empty word cannot change a first answer of 1 to 0.
example : winProb ((LazySampling.lazyRF (pair emptyWord true false) .empty).map Prod.fst) = 0 := by
  rw [LazySampling.lazyRF_map_fst]
  simp_rw [pair_run]
  rw [winProb_map_uniform]
  have hc : (univ.filter fun f : Word → Bits 1 =>
      ((f emptyWord 0 == true) && (f emptyWord 0 == false)) = true).card = 0 := by decide
  simp only [hc, Nat.cast_zero, zero_div]

-- Branch on the first answer: a 0 leads back to the same request; only the tables with
-- (emptyWord, zeroWord) = (1, 0) accept, which are again two of the eight tables.
example : winProb ((LazySampling.lazyRF adaptive .empty).map Prod.fst) = 1 / 4 := by
  rw [LazySampling.lazyRF_map_fst]
  simp_rw [adaptive_run]
  rw [winProb_map_uniform]
  have hc : (univ.filter fun f : Word → Bits 1 =>
      (f emptyWord 0 && !f (if f emptyWord 0 then zeroWord else emptyWord) 0) = true).card = 2 :=
    by decide
  have hsize : Fintype.card (Word → Bits 1) = 8 := by decide
  rw [hc, hsize]
  norm_num

-- With zero requested bits, two distinct requests both have the unique empty answer.
private def zeroBits : OracleComp Word (Bits 0) Bool :=
  .query emptyWord fun a => .query zeroWord fun b => .done (a == b)

example : winProb ((LazySampling.lazyRF zeroBits .empty).map Prod.fst) = 1 := by
  rw [LazySampling.lazyRF_map_fst]
  have h (f : Word → Bits 0) : zeroBits.run f = true := by
    apply run_of_eval
    have hEq : f emptyWord = f zeroWord := Subsingleton.elim _ _
    simp only [zeroBits, FreeM.evalPMF_liftBind, PMF.pure_bind, FreeM.evalPMF_pure', hEq,
      beq_self_eq_true]
  simp_rw [h]
  rw [show (fun _ : Word → Bits 0 => true) = Function.const _ true from rfl, PMF.map_const]
  simp

-- Client: the exact reduction applies to the adaptive experiment even without PRF security.
example : advantage
    ((uniformOfFintype (Bits 2 × Unit)).map fun ks =>
      adaptive.run fun w i => toy ks.1 (pad w) (Fin.castLE (by decide : 1 ≤ 2) i))
    ((uniformOfFintype Unit).bind fun _ => (LazySampling.lazyRF adaptive .empty).map Prod.fst) =
    prfAdvantage toy (fun _ : Unit => reduce adaptive) := by
  simpa only [reduce] using
    (pseudorandom_coins_from_prf (N := fun _ => 2) (ℓ := fun _ => 1) (S := fun _ => Unit)
      (fun _ => toy) (fun _ => by decide) (fun _ => pad) (fun _ => True)).1 0 (fun _ => adaptive)

end Cslib.Crypto.PRFTests
