/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.ComputationalIndistinguishability

/-! # Tests for computational indistinguishability of distribution ensembles

The input encoding keeps the security parameter and the sample apart, the relation is an
equivalence and passes along a finite chain, and a machine that answers `1` whatever it reads
has gap zero between any two ensembles. The one-step machine follows the one of
`CSLibExtTest/Computability/Machines/Turing/MultiTape/RandomTapeTests.lean`.
-/

open Turing Cslib.Turing Cslib.Turing.RandomTapeTM Cslib.Crypto.Framework MeasureTheory
open scoped ENNReal

namespace CSLibExtTest.ComputationalIndistinguishability

-- The security parameter is written in unary and closed by a zero, then the sample follows.
example : distinguisherInput 2 [false, true] = [true, true, false, false, true] := rfl

example : distinguisherInput 0 [] = [false] := rfl

-- Different parameters give different words, even with the same total length.
example : distinguisherInput 3 [] ≠ distinguisherInput 2 [true] := fun h => by
  have := (distinguisherInput_inj h).1
  omega

-- The sample is recovered too.
example {w w' : List Bool} (h : distinguisherInput 5 w = distinguisherInput 5 w') : w = w' :=
  (distinguisherInput_inj h).2

-- The relation is an equivalence, so it composes in both directions.
example (X : ℕ → PMF (List Bool)) : ComputationallyIndistinguishable X X :=
  ComputationallyIndistinguishable.refl X

example (X Y Z : ℕ → PMF (List Bool)) (hXY : ComputationallyIndistinguishable X Y)
    (hZY : ComputationallyIndistinguishable Z Y) : ComputationallyIndistinguishable X Z :=
  hXY.trans hZY.symm

example : Equivalence ComputationallyIndistinguishable :=
  ComputationallyIndistinguishable.equivalence

-- A chain of fixed length three is the same as two steps of transitivity.
example (F : ℕ → ℕ → PMF (List Bool)) (h : ∀ i < 3, ComputationallyIndistinguishable (F i)
    (F (i + 1))) : ComputationallyIndistinguishable (F 0) (F 3) :=
  ComputationallyIndistinguishable.chain h

-- An empty chain is reflexivity.
example (F : ℕ → ℕ → PMF (List Bool)) : ComputationallyIndistinguishable (F 0) (F 0) :=
  ComputationallyIndistinguishable.chain (m := 0) (fun _ hi => absurd hi (by omega))

-- Ensembles that agree at an index leave every machine no gap there.
example {k s : ℕ} (M : RandomTapeTM k s) (hM : M.IsPPT) (X Y : ℕ → PMF (List Bool)) (n : ℕ)
    (hXY : X n = Y n) : distinguisherGap M hM X Y n = 0 := by
  simp [distinguisherGap, distinguisherBit, hXY, advantage]

-- One transition: emit a bit chosen from the scanned random cell, then halt.
private def single (emit : Option Bool → Option Bool) : RandomTapeTM 0 1 where
  start := 0
  transition _ _ w := ⟨0, fun _ ↦ (none, 0), emit (w 0), none⟩
  readOnly _ _ _ := rfl

private theorem single_time (emit) : (single emit).RunsInTime (fun _ ↦ 1) := by
  intro x r
  rw [run_eq_iterate]; rfl

private theorem single_ppt (emit) : (single emit).IsPPT :=
  ⟨1, by simpa [RunsInTime] using single_time emit⟩

private theorem single_output (emit) (x : List Bool) (r : ℤ → Bool) :
    ((single emit).run x r 1).output = (emit (some (r 0))).toList := by
  rw [run_eq_iterate]
  simp [single, Cslib.Turing.MultiTapeTM.stepWith, Cfg.workTapeSymbols, loadTape]

private theorem outputLaw_const (x : List Bool) :
    (single fun _ ↦ some true).outputLaw (single_ppt _) x = PMF.pure [true] := by
  refine PMF.ext fun y ↦ ?_
  rw [outputLaw_apply _ _ (single_time _)]
  by_cases hy : y = [true]
  · subst hy
    simp [single_output]
  · have hset : {r : ℤ → Bool | ((single fun _ ↦ some true).run x r 1).output = y} = ∅ := by
      ext r
      simp [single_output, Ne.symm hy]
    rw [hset, measure_empty]
    simp [PMF.pure_apply, hy]

-- A machine whose answer ignores what it reads cannot separate any pair of ensembles.
example (X Y : ℕ → PMF (List Bool)) (n : ℕ) :
    distinguisherGap (single fun _ ↦ some true) (single_ppt _) X Y n = 0 := by
  simp [distinguisherGap, distinguisherBit, outputLaw_const, advantage]

-- Scan right over the input while the scanned symbol is `1`; at the first other cell move on,
-- then emit the symbol scanned there and halt. On `1^n 0 w` it emits the first bit of `w`.
private def scan : RandomTapeTM 0 2 where
  start := 0
  transition q a _ := ⟨1, fun _ ↦ (none, 0), if q = 0 then none else a,
    if q = 0 then (if a = some true then some 0 else some 1) else none⟩
  readOnly _ _ _ := rfl

private theorem scan_step_none {x : List Bool} (c : Cfg 1 Bool (Fin 2) x) (h : c.state = none) :
    MultiTapeTM.stepWith scan.transition c = c := by
  simp [MultiTapeTM.stepWith, h]

private theorem scan_invariant (x : List Bool) (r : ℤ → Bool) (j : ℕ) :
    let c := (MultiTapeTM.stepWith scan.transition)^[j] (loadTape r (.init scan.start x))
    c.state = none ∨ c.state = some 1 ∨ (c.state = some 0 ∧ c.inputPos.val = j + 1) := by
  induction j with
  | zero => simp [loadTape, scan]
  | succ j ih =>
    simp only [Function.iterate_succ_apply'] at ih ⊢
    set c := (MultiTapeTM.stepWith scan.transition)^[j] (loadTape r (.init scan.start x))
    rcases ih with h | h | ⟨h, hp⟩
    · left; rw [scan_step_none c h]; exact h
    · left; simp [MultiTapeTM.stepWith, h, scan, Action.apply]
    · by_cases ha : c.inputSymbol = some true
      · right; right
        have hne : c.inputPos.val ≠ x.length + 1 := by
          intro hb
          rw [inputSymbol_eq_none_of_boundary (Or.inr hb)] at ha
          exact absurd ha (by simp)
        simp only [MultiTapeTM.stepWith, h, scan, Action.apply, ha]
        refine ⟨by simp, ?_⟩
        rw [show (1 : SignType) = .pos from rfl, moveInputPos_pos_of_ne_right _ hne]
        simp [hp]
      · right; left
        simp [MultiTapeTM.stepWith, h, scan, Action.apply, ha]

private theorem scan_time : scan.RunsInTime (fun n ↦ n + 2) := by
  intro x r
  rw [run_eq_iterate]
  show ((MultiTapeTM.stepWith scan.transition)^[x.length + 1 + 1]
    (loadTape r (.init scan.start x))).state = none
  have h1 := scan_invariant x r (x.length + 1)
  simp only at h1
  rw [Function.iterate_succ_apply']
  set c := (MultiTapeTM.stepWith scan.transition)^[x.length + 1] (loadTape r (.init scan.start x))
  rcases h1 with h | h | ⟨_, hp⟩
  · rw [scan_step_none _ h]; exact h
  · simp only [MultiTapeTM.stepWith, h]
    simp [scan, Action.apply]
  · have := c.inputPos.isLt
    omega

private theorem scan_ppt : scan.IsPPT :=
  ⟨Polynomial.X + 2, by simpa [RunsInTime] using scan_time⟩

private theorem scan_prefix (n : ℕ) (b : Bool) (r : ℤ → Bool) (j : ℕ) (hj : j ≤ n) :
    let c := (MultiTapeTM.stepWith scan.transition)^[j]
      (loadTape r (.init scan.start (distinguisherInput n [b])))
    c.state = some 0 ∧ c.inputPos.val = j + 1 ∧ c.output = [] := by
  induction j with
  | zero => simp [loadTape, scan]
  | succ j ih =>
    simp only [Function.iterate_succ_apply'] at ih ⊢
    set c := (MultiTapeTM.stepWith scan.transition)^[j]
      (loadTape r (.init scan.start (distinguisherInput n [b])))
    obtain ⟨h, hp, ho⟩ := ih (by omega)
    have ha : c.inputSymbol = some true := by
      rw [inputSymbolInner j (by omega) (by simp [distinguisherInput]; omega)]
      simp [distinguisherInput, List.getElem_append_left, (by omega : j < n)]
    have hne : c.inputPos.val ≠ (distinguisherInput n [b]).length + 1 := by
      simp [distinguisherInput]; omega
    simp only [MultiTapeTM.stepWith, h, scan, Action.apply, ha]
    refine ⟨by simp, ?_, by simp [ho]⟩
    rw [show (1 : SignType) = .pos from rfl, moveInputPos_pos_of_ne_right _ hne]
    simp [hp]

private theorem scan_run (n : ℕ) (b : Bool) (r : ℤ → Bool) :
    (scan.run (distinguisherInput n [b]) r (n + 2)).Halted ∧
      (scan.run (distinguisherInput n [b]) r (n + 2)).output = [b] := by
  rw [run_eq_iterate, Function.iterate_succ_apply', Function.iterate_succ_apply']
  obtain ⟨h, hp, ho⟩ := scan_prefix n b r n le_rfl
  set c := (MultiTapeTM.stepWith scan.transition)^[n]
    (loadTape r (.init scan.start (distinguisherInput n [b])))
  have ha : c.inputSymbol = some false := by
    rw [inputSymbolInner n (by omega) (by simp [distinguisherInput])]
    simp [distinguisherInput]
  have hne : c.inputPos.val ≠ (distinguisherInput n [b]).length + 1 := by
    simp [distinguisherInput]; omega
  set c1 := MultiTapeTM.stepWith scan.transition c with hc1
  have h1 : c1.state = some 1 ∧ c1.inputPos.val = n + 2 ∧ c1.output = [] := by
    simp only [hc1, MultiTapeTM.stepWith, h, scan, Action.apply, ha]
    refine ⟨by simp, ?_, by simp [ho]⟩
    rw [show (1 : SignType) = .pos from rfl, moveInputPos_pos_of_ne_right _ hne]
    simp [hp]
  have ha1 : c1.inputSymbol = some b := by
    rw [inputSymbolInner (n + 1) (by omega) (by simp [distinguisherInput])]
    simp [distinguisherInput]
  simp only [MultiTapeTM.stepWith, h1.1]
  simp [scan, Action.apply, ha1, h1.2.2]

private theorem scan_outputLaw (n : ℕ) (b : Bool) :
    scan.outputLaw scan_ppt (distinguisherInput n [b]) = PMF.pure [b] := by
  have hout : ∀ r, (scan.run (distinguisherInput n [b]) r
      ((distinguisherInput n [b]).length + 2)).output = [b] := by
    intro r
    rw [show scan.run (distinguisherInput n [b]) r ((distinguisherInput n [b]).length + 2) =
      scan.run (distinguisherInput n [b]) r (n + 2) from
        _root_.Turing.MultiTapeTM.runFrom_eq_of_halt _ _ (by simp [distinguisherInput])
          (scan_run n b r).1]
    exact (scan_run n b r).2
  refine PMF.ext fun y ↦ ?_
  rw [outputLaw_apply _ _ scan_time]
  by_cases hy : y = [b]
  · subst hy
    simp [hout]
  · have hset : {r : ℤ → Bool | (scan.run (distinguisherInput n [b]) r
        ((distinguisherInput n [b]).length + 2)).output = y} = ∅ := by
      ext r
      simp [hout, Ne.symm hy]
    rw [hset, measure_empty]
    simp [PMF.pure_apply, hy]

-- On every security parameter the scanning machine answers `1` on the sample `[true]` and `0` on
-- the sample `[false]`.
example (n : ℕ) : distinguisherBit scan scan_ppt n (PMF.pure [true]) = PMF.pure true := by
  simp [distinguisherBit, scan_outputLaw, PMF.pure_map]

example (n : ℕ) : distinguisherBit scan scan_ppt n (PMF.pure [false]) = PMF.pure false := by
  simp [distinguisherBit, scan_outputLaw, PMF.pure_map]

-- A machine that skips the unary prefix separates the point masses at `[true]` and `[false]`
-- with gap `1` at every security parameter, so these ensembles are not computationally
-- indistinguishable.
example : ¬ ComputationallyIndistinguishable (fun _ ↦ PMF.pure [true])
    (fun _ ↦ PMF.pure [false]) := by
  intro h
  have hgap : distinguisherGap scan scan_ppt (fun _ ↦ PMF.pure [true])
      (fun _ ↦ PMF.pure [false]) = fun _ ↦ 1 := by
    funext n
    simp [distinguisherGap, distinguisherBit, scan_outputLaw, advantage, winProb]
  exact not_negligibleAdv_const one_pos (hgap ▸ h 0 2 scan scan_ppt)

end CSLibExtTest.ComputationalIndistinguishability
