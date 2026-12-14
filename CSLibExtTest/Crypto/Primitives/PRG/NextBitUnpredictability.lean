/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Crypto.Primitives.PRG.NextBitUnpredictability

/-! # Tests for next-bit unpredictability

A generator whose output does not depend on its seed is predicted perfectly by a machine that
always guesses `true`, so it is not next-bit unpredictable. The one-step machine follows the
pattern of `CSLibExtTest.RandomTapeTM`.
-/

open Turing Cslib.Turing Cslib.Turing.RandomTapeTM Cslib.Crypto.Framework Cslib.Crypto.PRG
open scoped ENNReal

namespace CSLibExtTest.Crypto.PRG.NextBitUnpredictability

/-- A machine that emits `true` and halts after one transition, whatever its input and random
tape. -/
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
    alwaysTrue.outputLaw alwaysTrue_ppt x [true] = 1 := by
  rw [outputLaw_apply _ _ alwaysTrue_time]
  have h : {r : ℤ → Bool | (alwaysTrue.run x r 1).output = [true]} = Set.univ := by
    ext r
    simp [alwaysTrue_output]
  rw [h]
  simp

private theorem alwaysTrue_guess (x : List Bool) (S : Set (List Bool)) (hS : [true] ∈ S) :
    (alwaysTrue.outputLaw alwaysTrue_ppt x).toOuterMeasure S = 1 := by
  rw [PMF.toOuterMeasure_apply_eq_one_iff,
    (PMF.apply_eq_one_iff _ [true]).1 (alwaysTrue_outputLaw x)]
  simpa using hS

/-- The generator that ignores its seed and outputs the single bit `true`. -/
private def constGen : (n : ℕ) → (Fin n → Bool) → List Bool := fun _ _ => [true]

/-- The machine that always guesses `true` predicts the constant generator perfectly. -/
private theorem nextBitSucc_constGen (n : ℕ) :
    nextBitSucc constGen alwaysTrue_ppt n 0 = 1 := by
  have hmass : ∀ seed : Fin n → Bool,
      ((alwaysTrue.outputLaw alwaysTrue_ppt
          (predictorInput n 0 ((constGen n seed).take 0))).toOuterMeasure
        {w : List Bool | w.headD false = (constGen n seed).getD 0 false}).toReal = 1 := by
    intro seed
    rw [alwaysTrue_guess _ _ (by simp [constGen])]
    simp
  rw [nextBitSucc]
  simp only [hmass, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
  rw [Fintype.card_fun]
  simp

/-- The advantage of that machine against the constant generator is one half at every security
parameter, so the generator is not next-bit unpredictable. -/
private theorem not_isNextBitUnpredictable_constGen :
    ¬ IsNextBitUnpredictable constGen fun _ => 1 := by
  intro h
  have hmax : ∀ n, nextBitMaxAdv constGen alwaysTrue_ppt (fun _ => 1) n = 1 / 2 := by
    intro n
    rw [nextBitMaxAdv]
    simp only [Finset.range_one, Finset.fold_singleton, nextBitAdv, nextBitSucc_constGen]
    norm_num
  have := h alwaysTrue alwaysTrue_ppt
  rw [show nextBitMaxAdv constGen alwaysTrue_ppt (fun _ => 1) = fun _ => (1 : ℝ) / 2 from
    funext hmax] at this
  exact not_negligibleAdv_const (by norm_num) this

/-- With no positions to predict, the largest advantage is zero. -/
private theorem nextBitMaxAdv_of_length_zero (G : (n : ℕ) → (Fin n → Bool) → List Bool)
    (n : ℕ) : nextBitMaxAdv G alwaysTrue_ppt (fun _ => 0) n = 0 := by
  simp [nextBitMaxAdv]


/-- A guess and its negation together have probability one. -/
private theorem toReal_headD_add_not {p : PMF (List Bool)} (b : Bool) :
    (p.toOuterMeasure {w : List Bool | w.headD false = b}).toReal +
      (p.toOuterMeasure {w : List Bool | w.headD false = !b}).toReal = 1 := by
  have hc : {w : List Bool | w.headD false = !b} = {w : List Bool | w.headD false = b}ᶜ := by
    ext w
    cases b <;> simp
  have hsum : p.toOuterMeasure {w : List Bool | w.headD false = b} +
      p.toOuterMeasure {w : List Bool | w.headD false = !b} = 1 := by
    rw [hc, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
      ← CompleteLattice.summable.tsum_add CompleteLattice.summable]
    simp only [Set.indicator_self_add_compl_apply]
    exact p.tsum_coe
  have h1 : p.toOuterMeasure {w : List Bool | w.headD false = b} ≠ ∞ := by
    intro h; rw [h, top_add] at hsum; exact ENNReal.top_ne_one hsum
  have h2 : p.toOuterMeasure {w : List Bool | w.headD false = !b} ≠ ∞ := by
    intro h; rw [h, add_top] at hsum; exact ENNReal.top_ne_one hsum
  rw [← ENNReal.toReal_add h1 h2, hsum, ENNReal.toReal_one]

/-- The generator that outputs its seed. -/
private def idGen : (n : ℕ) → (Fin n → Bool) → List Bool := fun _ seed => List.ofFn seed

/-- Every probabilistic polynomial-time predictor guesses each bit of the seed with probability
exactly one half from the bits before it. -/
private theorem nextBitSucc_idGen {k s : ℕ} {P : RandomTapeTM k s} (hP : P.IsPPT) {n i : ℕ}
    (hi : i < n) : nextBitSucc idGen hP n i = 1 / 2 := by
  set j : Fin n := ⟨i, hi⟩
  let σ : (Fin n → Bool) → (Fin n → Bool) := fun seed => Function.update seed j (!seed j)
  have hσ : Function.Involutive σ := by
    intro seed
    funext m
    by_cases hm : m = j
    · subst hm; simp [σ]
    · simp [σ, Function.update_of_ne hm]
  let f : (Fin n → Bool) → ℝ := fun seed =>
    ((P.outputLaw hP (predictorInput n i ((idGen n seed).take i))).toOuterMeasure
      {w : List Bool | w.headD false = (idGen n seed).getD i false}).toReal
  have htake : ∀ seed, (idGen n (σ seed)).take i = (idGen n seed).take i := by
    intro seed
    apply List.ext_getElem
    · simp [idGen]
    · intro m h₁ h₂
      have hm : m < i := by simp [idGen] at h₁; omega
      have hne : (⟨m, by omega⟩ : Fin n) ≠ j := by
        intro h; simp [j, Fin.ext_iff] at h; omega
      simp [idGen, σ, Function.update_of_ne hne]
  have hget : ∀ seed, (idGen n seed).getD i false = seed j := by
    intro seed
    simp [idGen, j, List.getD_eq_getElem?_getD, hi]
  have hpair : ∀ seed, f seed + f (σ seed) = 1 := by
    intro seed
    simp only [f, htake, hget]
    simpa [σ] using toReal_headD_add_not (seed j)
  have hsum : ∑ seed, f (σ seed) = ∑ seed, f seed := Equiv.sum_comp (hσ.toPerm σ) f
  have h2 : 2 * ∑ seed, f seed = 2 ^ n := by
    calc 2 * ∑ seed, f seed = ∑ seed, (f seed + f (σ seed)) := by
          rw [Finset.sum_add_distrib, hsum]; ring
      _ = 2 ^ n := by simp [hpair]
  change (∑ seed, f seed) / 2 ^ n = 1 / 2
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  linarith

/-- The identity generator, with output length `n`, is next-bit unpredictable. -/
private theorem isNextBitUnpredictable_idGen : IsNextBitUnpredictable idGen fun n => n := by
  intro k s P hP
  have h : nextBitMaxAdv idGen hP (fun n => n) = fun _ => 0 := by
    funext n
    refine le_antisymm ((Finset.fold_max_le _).2 ⟨le_rfl, fun i hi => ?_⟩)
      ((Finset.le_fold_max _).2 (Or.inl le_rfl))
    simp [nextBitAdv, nextBitSucc_idGen hP (Finset.mem_range.1 hi)]
  rw [h]
  exact negligibleAdv_zero

/-- The generator that ignores its seed and outputs `true, true`. -/
private def constGen₂ : (n : ℕ) → (Fin n → Bool) → List Bool := fun _ _ => [true, true]

/-- With two perfectly predicted positions the greatest advantage is one half, a maximum and not
a sum. -/
private theorem nextBitMaxAdv_constGen₂ (n : ℕ) :
    nextBitMaxAdv constGen₂ alwaysTrue_ppt (fun _ => 2) n = 1 / 2 := by
  have hadv : ∀ i ∈ Finset.range 2, |nextBitAdv constGen₂ alwaysTrue_ppt n i| = 1 / 2 := by
    intro i hi
    have hi : i < 2 := Finset.mem_range.1 hi
    have hmass : ∀ seed : Fin n → Bool,
        ((alwaysTrue.outputLaw alwaysTrue_ppt
            (predictorInput n i ((constGen₂ n seed).take i))).toOuterMeasure
          {w : List Bool | w.headD false = (constGen₂ n seed).getD i false}).toReal = 1 := by
      intro seed
      rw [alwaysTrue_guess _ _ (by interval_cases i <;> simp [constGen₂])]
      simp
    rw [nextBitAdv, nextBitSucc]
    simp only [hmass, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_fun]
    norm_num
  refine le_antisymm ((Finset.fold_max_le _).2 ⟨by norm_num, fun i hi => (hadv i hi).le⟩) ?_
  exact (Finset.le_fold_max _).2 (Or.inr ⟨0, by simp, (hadv 0 (by simp)).ge⟩)

end CSLibExtTest.Crypto.PRG.NextBitUnpredictability
