/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FiniteStateChannel

open InformationTheory
open scoped ENNReal

noncomputable section

private def delay : FiniteStateChannel Bool Bool Bool where
  initial := false
  step x s := PMF.pure (s, x)

private def word₀ : Fin 0 → Bool := Fin.elim0

private def word₁ (b : Bool) : Fin 1 → Bool := Fin.snoc word₀ b

private def word₂ (a b : Bool) : Fin 2 → Bool := Fin.snoc (word₁ a) b

private theorem snoc₁_zero (ys : Fin 0 → Bool) (b : Bool) :
    Fin.snoc (α := fun _ : Fin 1 => Bool) ys b 0 = b := by
  rw [show (0 : Fin 1) = Fin.last 0 from Subsingleton.elim _ _, Fin.snoc_last]

-- The second output is the first input, not the second input or the original state.
example : delay.blockFrom false (word₂ true false) = PMF.pure (word₂ false true, false) := by
  rw [FiniteStateChannel.blockFrom_succ]
  simp only [word₂, Fin.init_snoc, Fin.snoc_last]
  rw [FiniteStateChannel.blockFrom_succ]
  simp [word₁, word₀, delay, snoc₁_zero, PMF.pure_bind, PMF.pure_map]

-- Changing only the initial state changes the first output but leaves the restored state alone.
example : delay.outputFrom true (word₂ true false) = PMF.pure (word₂ true true) := by
  unfold FiniteStateChannel.outputFrom
  rw [FiniteStateChannel.blockFrom_succ]
  simp only [word₂, Fin.init_snoc, Fin.snoc_last]
  rw [FiniteStateChannel.blockFrom_succ]
  simp [word₁, word₀, delay, snoc₁_zero, PMF.pure_bind, PMF.pure_map]

private def constantDecoder : FiniteStateChannel.Code Bool Bool Bool 1 1 where
  encode m _ := word₁ (decide (m = 1))
  decode _ _ := 0

-- The two messages contribute one success and one error, all under the actual output law.
example : delay.averageErrorFrom false constantDecoder = 1 / 2 := by
  classical
  unfold FiniteStateChannel.averageErrorFrom
  rw [Fin.sum_univ_two]
  norm_num [constantDecoder, PMF.map_const, Function.const_def, PMF.pure_apply]

private def identityChannel : FiniteStateChannel Bool Bool Unit where
  initial := ()
  step x _ := PMF.pure (x, ())

-- A one-state deterministic transition factors into its two true marginals.
example : identityChannel.IsProductForm := by
  intro x s y t
  cases s
  cases t
  by_cases h : y = x <;> simp [identityChannel, PMF.pure_map, PMF.pure_apply, h]

private def identityCode : FiniteStateChannel.Code Bool Bool Unit 1 1 where
  encode m _ := word₁ (decide (m = 1))
  decode y _ := if y (Fin.last 0) then 1 else 0

-- With the same input words, a one-state noiseless channel can decode both messages.
example : identityChannel.averageErrorFrom () identityCode = 0 := by
  classical
  unfold FiniteStateChannel.averageErrorFrom
  rw [Fin.sum_univ_two]
  norm_num [identityCode, identityChannel, FiniteStateChannel.outputFrom,
    FiniteStateChannel.blockFrom_succ, word₁, word₀, snoc₁_zero, PMF.pure_bind, PMF.pure_map,
    PMF.pure_apply]

example (C : FiniteStateChannel Bool Bool Bool) : ¬ C.AchievableFrom C.initial 0 := by
  intro h
  exact (lt_irrefl 0) h.1

#print axioms FiniteStateChannel.blockFrom_succ_apply
#print axioms FiniteStateChannel.capacity
#print axioms FiniteStateChannel.InformationStable
