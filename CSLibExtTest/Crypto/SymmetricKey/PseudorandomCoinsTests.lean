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

private def secondBitZero (next : Bool → Word) : OracleComp Word (Bits 1) Bool :=
  .query emptyWord fun u => .query (next (u 0)) fun v => .done (!v 0)

private def nextRequest (b : Bool) : Word := if b then zeroWord else emptyWord
private def adaptive : OracleComp Word (Bits 1) Bool := secondBitZero nextRequest

private def reduce (c : OracleComp Word (Bits 1) Bool) : OracleComp (Bits 2) (Bits 2) Bool :=
  OracleComp.reindex pad (fun _ y i => y (Fin.castLE (by decide) i)) c

private theorem pair_run (f : Word → Bits 1) (w : Word) (a b : Bool) :
    (pair w a b).run f = ((f emptyWord 0 == a) && (f w 0 == b)) := by
  apply run_of_eval
  simp only [pair, FreeM.evalPMF_liftBind, PMF.pure_bind, FreeM.evalPMF_pure']

private theorem secondBitZero_run (next : Bool → Word) (f : Word → Bits 1) :
    (secondBitZero next).run f = !f (next (f emptyWord 0)) 0 := by
  apply run_of_eval
  simp only [secondBitZero, FreeM.evalPMF_liftBind, PMF.pure_bind, FreeM.evalPMF_pure']

-- The zero key and requests of lengths 0 and 1 give first bits 1 and 0, not the suffix 0 and 1.
example : (reduce (pair zeroWord true false)).run (toy fun _ => false) = true := by
  rw [reduce, OracleComp.run_reindex, pair_run]
  decide

-- This key gives a first answer of 0; repeating the request must accept, not take the fresh branch.
example : (reduce adaptive).run (toy fun _ => true) = true := by
  rw [reduce, OracleComp.run_reindex, adaptive, secondBitZero_run]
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

private noncomputable def ideal (c : OracleComp Word (Bits 1) Bool) : PMF Bool :=
  (LazySampling.lazyRF c .empty).map Prod.fst

-- Six of eight tables accept: four have first answer 0 (repeat), and two have first
-- answer 1 and fresh answer 0. The third word's answer never affects the run.
private theorem adaptive_ideal : winProb (ideal adaptive) = 3 / 4 := by
  rw [ideal, LazySampling.lazyRF_map_fst, adaptive]
  simp_rw [secondBitZero_run]
  rw [winProb_map_uniform]
  have hc : (univ.filter fun f : Word → Bits 1 =>
      (!f (nextRequest (f emptyWord 0)) 0) = true).card = 6 := by decide
  have hsize : Fintype.card (Word → Bits 1) = 8 := by decide
  rw [hc, hsize]
  norm_num

-- Neither fixed second request has the adaptive law: each accepts four of eight tables.
example (fresh : Bool) : winProb (ideal (secondBitZero (fun _ => nextRequest fresh))) = 1 / 2 := by
  rw [ideal, LazySampling.lazyRF_map_fst]
  simp_rw [secondBitZero_run]
  rw [winProb_map_uniform]
  have hc : (univ.filter fun f : Word → Bits 1 =>
      (!f (nextRequest fresh) 0) = true).card = 4 := by cases fresh <;> decide
  have hsize : Fintype.card (Word → Bits 1) = 8 := by decide
  rw [hc, hsize]
  norm_num

private def toyOracle (k : Bits 2) (w : Word) (i : Fin 1) : Bool :=
  toy k (pad w) (Fin.castLE (by decide) i)

-- If the first reply is 0 it is repeated; otherwise the fresh reply is 0 because the
-- two encoded requests start with opposite bits. This covers every choice of the key.
private theorem adaptive_toy (k : Bits 2) : adaptive.run (toyOracle k) = true := by
  rw [adaptive, secondBitZero_run]
  cases h : k 0 <;> simp [toyOracle, toy, pad, words, code, nextRequest, emptyWord, zeroWord, word, h]

private noncomputable def coinReal : PMF Bool :=
  (uniformOfFintype (Bits 2 × Unit)).map fun ks => adaptive.run (toyOracle ks.1)

private theorem coinReal_pure : coinReal = PMF.pure true := by
  simp only [coinReal, adaptive_toy]
  exact PMF.map_const _ _

-- The PRF's full random table has two distinct coordinates that affect acceptance.
-- Of their four equiprobable bit pairs, (0, 0), (0, 1), and (1, 0) accept.
private theorem reduction_rand :
    winProb ((uniformOfFintype (Bits 2 → Bits 2)).map fun f => (reduce adaptive).run f) = 3 / 4 := by
  let e : Bool ↪ Bits 2 × Fin 2 :=
    ⟨fun b => (pad (nextRequest b), 0), by
      change ∀ a b : Bool, (pad (nextRequest a), (0 : Fin 2)) = (pad (nextRequest b), 0) → a = b
      decide⟩
  let observe (f : Bits 2 → Bits 2) (b : Bool) := f (pad (nextRequest b)) 0
  have h : (uniformOfFintype (Bits 2 → Bits 2)).map observe = uniformOfFintype (Bool → Bool) := by
    rw [← uniformOfFintype_map_equiv (Equiv.curry (Bits 2) (Fin 2) Bool), PMF.map_comp]
    exact uniformOfFintype_map_restrict (A := Bool) e
  calc
    _ = winProb (((uniformOfFintype (Bits 2 → Bits 2)).map observe).map fun g => !g (g false)) := by
      rw [PMF.map_comp]
      refine congrArg (fun g : (Bits 2 → Bits 2) → Bool =>
        winProb ((uniformOfFintype (Bits 2 → Bits 2)).map g)) ?_
      funext f
      rw [reduce, OracleComp.run_reindex, adaptive, secondBitZero_run]
      rfl
    _ = _ := by
      rw [h, winProb_map_uniform]
      have hc : (univ.filter fun g : Bool → Bool => (!g (g false)) = true).card = 3 := by decide
      have hsize : Fintype.card (Bool → Bool) = 4 := by decide
      rw [hc, hsize]
      norm_num

-- Compute the statistical distance from a certain acceptance without unfolding `advantage`.
private theorem advantage_certain_quarter (p : PMF Bool) (hp : winProb p = 3 / 4) :
    advantage (PMF.pure true) p = 1 / 4 := by
  have hfalse : (p false).toReal = 1 / 4 := by rw [toReal_apply_false, hp]; norm_num
  have htrue : (p true).toReal = 3 / 4 := by
    have h := congrArg ENNReal.toReal (apply_true_add_apply_false p)
    rw [ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _), ENNReal.toReal_one, hfalse] at h
    linarith
  rw [advantage_eq_dist, Cslib.Probability.PMF.dist_eq, Fintype.sum_bool, htrue, hfalse]
  norm_num [PMF.pure_apply]

-- The two advantages are calculated independently, not by the reduction theorem.
example : advantage coinReal ((uniformOfFintype Unit).bind fun _ => ideal adaptive) = 1 / 4 := by
  rw [coinReal_pure, uniformOfFintype_unique, PMF.pure_bind]
  exact advantage_certain_quarter _ adaptive_ideal

example : prfAdvantage toy (fun _ : Unit => reduce adaptive) = 1 / 4 := by
  rw [prfAdvantage_eq_advantage_bind, uniformOfFintype_unique, PMF.pure_bind, PMF.pure_bind]
  have h (k : Bits 2) : (reduce adaptive).run (toy k) = true := by
    rw [reduce, OracleComp.run_reindex]
    exact adaptive_toy k
  simp_rw [h]
  rw [show (fun _ : Bits 2 => true) = Function.const _ true from rfl, PMF.map_const]
  exact advantage_certain_quarter _ reduction_rand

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

-- When N = 0 no request word exists; a query-free experiment has no ideal randomness.
private abbrev NoRequests := {w : List Bool // w.length < 0}

local instance : IsEmpty NoRequests := ⟨fun w => Nat.not_lt_zero _ w.property⟩

local instance : Fintype NoRequests where
  elems := ∅
  complete w := isEmptyElim w

example :
    (LazySampling.lazyRF (.done true : OracleComp NoRequests (Bits 0) Bool) .empty).map Prod.fst =
      PMF.pure true := by
  rw [LazySampling.lazyRF_map_fst]
  have h (f : NoRequests → Bits 0) :
      (.done true : OracleComp NoRequests (Bits 0) Bool).run f = true :=
    run_of_eval f _ _ (FreeM.evalPMF_pure' _ _)
  simp only [h]
  exact PMF.map_const _ _

-- Client: the exact reduction applies to the adaptive experiment even without PRF security.
example : advantage coinReal ((uniformOfFintype Unit).bind fun _ => ideal adaptive) =
    prfAdvantage toy (fun _ : Unit => reduce adaptive) := by
  unfold coinReal toyOracle ideal reduce
  exact (pseudorandom_coins_from_prf (N := fun _ => 2) (ℓ := fun _ => 1) (S := fun _ => Unit)
    (fun _ => toy) (fun _ => by decide) (fun _ => pad) (fun _ => True)).1 0 (fun _ => adaptive)

end Cslib.Crypto.PRFTests
