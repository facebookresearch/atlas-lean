/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UniformNoiseOrderWidths
import Mathlib.Tactic

/-! # Realizing stochastic-order spectra of uniform noise widths

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Foundations and Trends in Theoretical Computer Science 7(1–3), §6.1.1, Definition 6.2 and Lemma 6.3,
p. 169. Vadhan compares probabilities of events under finite laws. The construction prescribing all
passing noise widths is local. -/

namespace UniformNoiseOrderWidthsTest
open MathlibExt.Probability.UniformNoiseOrderWidths

-- Widths 3 and 4 pass while width 5 fails: not an eventual-threshold-only model.
example : ∃ (K : ℕ) (N : ℤ) (P Q : ℤ → ℤ), 0<N ∧
    P K=N ∧ Q K=N ∧ passes P Q 3 ∧ passes P Q 4 ∧ ¬passes P Q 5 := by
  let A : Set ℕ := {n | n=0 ∨ n=3 ∨ n=4 ∨ 6≤n}
  have h : 0∈A ∧ ∀ u∈A,∀ v∈A,u+v∈A := by
    dsimp [A]; constructor <;> intros <;> omega
  obtain ⟨k,z,p,q,pos,_,high,_,eq⟩ := (realize A ⟨6,fun n hn ↦ Or.inr (Or.inr (Or.inr hn))⟩).1 h
  obtain ⟨hp,hq⟩ := high k le_rfl
  exact ⟨k,z,p,q,pos,hp,hq,(eq 3).1 (by decide),(eq 4).1 (by decide),
    fun f ↦ (show 5∉A by decide) ((eq 5).2 f)⟩

end UniformNoiseOrderWidthsTest
