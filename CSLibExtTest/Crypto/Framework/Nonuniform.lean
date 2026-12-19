/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Crypto.Framework.Nonuniform

/-! # Tests for security against adversaries with advice

The word an adversary with advice reads determines the security parameter, the advice and the
experiment's word, so each of the three reaches the machine. A one-step machine gives an
adversary with advice, so neither notion of security is vacuous, and a game that such an
adversary wins outright is secure under neither.
-/

open Turing Cslib.Turing Cslib.Turing.RandomTapeTM Cslib.Crypto.Framework
open MetaMathlibExt.BitstringEncoding

namespace CSLibExtTest.Crypto.Framework.Nonuniform

/-! ### The word the adversary reads -/

/-- The security parameter, the advice and the experiment's word are all recoverable from the
word the adversary reads, so none of the three is dropped. -/
private theorem adviceInput_injective {n n' : ℕ} {a x a' x' : List Bool}
    (h : adviceInput n a x = adviceInput n' a' x') : n = n' ∧ a = a' ∧ x = x' := by
  have hdec : (List.replicate n true, a, x) = (List.replicate n' true, a', x') := by
    have := congrArg (bitDecode (α := List Bool × List Bool × List Bool)) h
    rwa [adviceInput, adviceInput, bitDecode_bitEncode, bitDecode_bitEncode,
      Option.some_inj] at this
  have hrep : List.replicate n true = List.replicate n' true := congrArg Prod.fst hdec
  have ha : a = a' := congrArg (fun t => t.2.1) hdec
  have hx : x = x' := congrArg (fun t => t.2.2) hdec
  refine ⟨?_, ha, hx⟩
  simpa using congrArg List.length hrep

/-- Distinct advice strings are read as distinct words: the advice is not ignored. -/
private theorem adviceInput_ne_of_advice_ne {n : ℕ} {a a' x : List Bool} (h : a ≠ a') :
    adviceInput n a x ≠ adviceInput n a' x :=
  fun hEq => h (adviceInput_injective hEq).2.1

/-- Distinct experiment words are read as distinct words. -/
private theorem adviceInput_ne_of_word_ne {n : ℕ} {a x x' : List Bool} (h : x ≠ x') :
    adviceInput n a x ≠ adviceInput n a x' :=
  fun hEq => h (adviceInput_injective hEq).2.2

/-- Distinct security parameters are read as distinct words. -/
private theorem adviceInput_ne_of_param_ne {n n' : ℕ} {a x : List Bool} (h : n ≠ n') :
    adviceInput n a x ≠ adviceInput n' a x :=
  fun hEq => h (adviceInput_injective hEq).1

/-! ### A concrete adversary -/

/-- A machine that emits `true` and halts after one transition. -/
private def alwaysTrue : RandomTapeTM 0 1 where
  start := 0
  transition _ _ _ := ⟨0, fun _ => (none, 0), some true, none⟩
  readOnly _ _ _ := rfl

private theorem alwaysTrue_time : alwaysTrue.RunsInTime fun _ => 1 := by
  intro x r
  rw [run_eq_iterate]
  rfl

private theorem alwaysTrue_ppt : alwaysTrue.IsPPT :=
  ⟨1, by simpa [RunsInTime] using alwaysTrue_time⟩

private theorem alwaysTrue_output (x : List Bool) (r : ℤ → Bool) :
    (alwaysTrue.run x r 1).output = [true] := by
  rw [run_eq_iterate]
  simp [alwaysTrue, Cslib.Turing.MultiTapeTM.stepWith, loadTape]

private theorem alwaysTrue_outputLaw (x : List Bool) :
    alwaysTrue.outputLaw alwaysTrue_ppt x = PMF.pure [true] := by
  refine PMF.ext fun y => ?_
  rw [outputLaw_apply _ _ alwaysTrue_time, PMF.pure_apply]
  have h : {r : ℤ → Bool | (alwaysTrue.run x r 1).output = y} =
      if [true] = y then Set.univ else ∅ := by
    ext r
    by_cases hy : [true] = y <;> simp [alwaysTrue_output, hy]
  rw [h]
  by_cases hy : [true] = y
  · simp [hy, MeasureTheory.measure_univ]
  · simp [hy, Ne.symm hy]

/-- The behaviour of that machine with any advice: the output `[true]` with probability one. -/
private theorem adviceBehaviour_alwaysTrue (α : ℕ → List Bool) (n : ℕ) (x : List Bool) :
    adviceBehaviour alwaysTrue_ppt α n x = PMF.pure [true] :=
  alwaysTrue_outputLaw _

/-- Adversaries with advice exist, with any advice sequence of polynomially bounded length, so
nonuniform security is not vacuous. -/
private theorem hasAdviceAdversary_alwaysTrue (p : Polynomial ℕ) (α : ℕ → List Bool)
    (hα : ∀ n, (α n).length ≤ p.eval n) :
    HasAdviceAdversary (adviceBehaviour alwaysTrue_ppt α) :=
  ⟨0, 1, alwaysTrue, alwaysTrue_ppt, p, α, hα, rfl⟩

/-- Adversaries without advice exist too. -/
private theorem hasUniformAdversary_alwaysTrue :
    HasUniformAdversary (adviceBehaviour alwaysTrue_ppt fun _ => []) :=
  ⟨0, 1, alwaysTrue, alwaysTrue_ppt, rfl⟩

/-! ### Secure and insecure games -/

/-- The game that gives every adversary no advantage is nonuniformly secure, and so uniformly
secure. -/
private theorem nonuniformlySecure_zero :
    NonuniformlySecure fun (_ : ℕ) (_ : List Bool → PMF (List Bool)) => (0 : ℝ) :=
  fun _ _ => negligibleAdv_zero

private example :
    UniformlySecure fun (_ : ℕ) (_ : List Bool → PMF (List Bool)) => (0 : ℝ) :=
  UniformlySecure.of_nonuniformlySecure nonuniformlySecure_zero

/-- The game that rewards an adversary for answering `[true]`. -/
private noncomputable def guessTrue (_n : ℕ) (B : List Bool → PMF (List Bool)) : ℝ :=
  (B [] [true]).toReal

/-- That game is secure under neither notion: the one-step machine wins it with advantage one
at every security parameter. -/
private theorem not_uniformlySecure_guessTrue : ¬ UniformlySecure guessTrue := by
  intro h
  have hb := h _ hasUniformAdversary_alwaysTrue
  rw [show (fun n => guessTrue n (adviceBehaviour alwaysTrue_ppt (fun _ => []) n)) =
      fun _ => (1 : ℝ) from funext fun n => by
        simp [guessTrue, adviceBehaviour_alwaysTrue]] at hb
  exact not_negligibleAdv_const one_pos hb

private example : ¬ NonuniformlySecure guessTrue :=
  fun h => not_uniformlySecure_guessTrue (UniformlySecure.of_nonuniformlySecure h)


/-! ### The advice and the security parameter reach the machine -/

/-- A machine that copies its input to its output, moving right, and halts on the blank after
the input. -/
private def echo : RandomTapeTM 0 1 where
  start := 0
  transition _ a _ := ⟨1, fun _ => (none, 0), a, a.map fun _ => 0⟩
  readOnly _ _ _ := rfl

private theorem echo_scan (x : List Bool) (r : ℤ → Bool) (j : ℕ) (hj : j ≤ x.length) :
    let c := (MultiTapeTM.stepWith echo.transition)^[j] (loadTape r (.init echo.start x))
    c.state = some 0 ∧ c.inputPos.val = j + 1 ∧ c.output = x.take j := by
  induction j with
  | zero => simp [loadTape, echo]
  | succ j ih =>
    simp only [Function.iterate_succ_apply'] at ih ⊢
    set c := (MultiTapeTM.stepWith echo.transition)^[j] (loadTape r (.init echo.start x))
    obtain ⟨h, hp, ho⟩ := ih (by omega)
    have ha : c.inputSymbol = some x[j] := inputSymbolInner j (by omega) (by omega)
    have hne : c.inputPos.val ≠ x.length + 1 := by omega
    simp only [MultiTapeTM.stepWith, h, echo, Action.apply, ha]
    refine ⟨by simp, ?_, ?_⟩
    swap
    · rw [List.take_succ_eq_append_getElem (by omega : j < x.length), ← ho]
      rfl
    rw [show (1 : SignType) = .pos from rfl, moveInputPos_pos_of_ne_right _ hne]
    simp [hp]

private theorem echo_run (x : List Bool) (r : ℤ → Bool) :
    (echo.run x r (x.length + 1)).Halted ∧ (echo.run x r (x.length + 1)).output = x := by
  rw [run_eq_iterate, Function.iterate_succ_apply']
  obtain ⟨h, hp, ho⟩ := echo_scan x r x.length le_rfl
  set c := (MultiTapeTM.stepWith echo.transition)^[x.length] (loadTape r (.init echo.start x))
  have ha : c.inputSymbol = none := inputSymbol_eq_none_of_boundary (Or.inr hp)
  simp only [MultiTapeTM.stepWith, h]
  simp [echo, Action.apply, ha, ho, Cfg.Halted]

private theorem echo_time : echo.RunsInTime fun n => n + 1 :=
  fun x r => (echo_run x r).1

private theorem echo_ppt : echo.IsPPT :=
  ⟨Polynomial.X + 1, by simpa [RunsInTime] using echo_time⟩

private theorem echo_outputLaw (x : List Bool) : echo.outputLaw echo_ppt x = PMF.pure x := by
  refine PMF.ext fun y => ?_
  rw [outputLaw_apply _ _ echo_time, PMF.pure_apply]
  by_cases hy : x = y
  · subst hy
    simp [(echo_run _ _).2]
  · have hset : {r : ℤ → Bool | (echo.run x r (x.length + 1)).output = y} = ∅ := by
      ext r
      simp [(echo_run x r).2, hy]
    rw [hset, MeasureTheory.measure_empty]
    simp [Ne.symm hy]

/-- With the copying machine, the adversary answers the very word it reads. -/
private theorem adviceBehaviour_echo (α : ℕ → List Bool) (n : ℕ) (x : List Bool) :
    adviceBehaviour echo_ppt α n x = PMF.pure (adviceInput n (α n) x) :=
  echo_outputLaw _

private theorem pure_ne_pure {u v : List Bool} (h : u ≠ v) :
    (PMF.pure u : PMF (List Bool)) ≠ PMF.pure v := by
  intro hp
  have := congrArg (fun p : PMF (List Bool) => p u) hp
  simp [PMF.pure_apply, h] at this

/-- The advice reaches the machine: one machine with two different advice sequences behaves
differently, so an adversary with advice is not one that ignores its advice. -/
private example :
    adviceBehaviour echo_ppt (fun _ => [true]) 0 [] ≠
      adviceBehaviour echo_ppt (fun _ => []) 0 [] := by
  rw [adviceBehaviour_echo, adviceBehaviour_echo]
  exact pure_ne_pure (adviceInput_ne_of_advice_ne (by simp))

/-- The security parameter reaches the machine. -/
private example :
    adviceBehaviour echo_ppt (fun _ => []) 0 [] ≠
      adviceBehaviour echo_ppt (fun _ => []) 1 [] := by
  rw [adviceBehaviour_echo, adviceBehaviour_echo]
  exact pure_ne_pure (adviceInput_ne_of_param_ne (by simp))

/-! ### The advice bound -/

/-- The bound on the advice compares its length with the polynomial, so a sequence that grows
too fast fails it: advice of length `2 ^ n` is not bounded by the polynomial `X`. -/
private example :
    ¬ ∀ n, (List.replicate (2 ^ n) true).length ≤ (Polynomial.X : Polynomial ℕ).eval n := by
  intro h
  have h3 := h 3
  norm_num at h3

end CSLibExtTest.Crypto.Framework.Nonuniform
