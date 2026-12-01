/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FiniteMultipleZetaLevelReversal
import Mathlib.Data.Fin.VecNotation

/-! # Tests for reversing colored finite multiple zeta values -/

open Filter MetaMathlibExt

private def colors (a : ZMod 4) : Option (Fin 2 → ZMod 4) :=
  if a = 3 then some ![1, 0] else none

-- At `p = 7` the sole admissible tuple is `(1, 3)`, contributing `5^2 = 4` modulo `7`.
-- The reflected colors are `(0, 2)`, selecting `(4, 6)` and giving `-(2^2 * 6) = 4`.
-- Complementing without reversing selects `(2, 4)` instead, giving `-(4^2 * 2) = 3`.
example :
    let c : ZMod 4 → Option (Fin 2 → ZMod 4) := fun a => if a = 3 then some ![1, 3] else none
    finiteMZVColored 7 4 ![1, 2] c = 4 ∧
      (-1) ^ (∑ i, (![1, 2] : Fin 2 → ℕ) i) *
        finiteMZVColored 7 4 (![1, 2] ∘ Fin.rev)
          (fun a => (c a).map fun β i => a - β (Fin.rev i)) = 4 := by
  simp only [finiteMZVColored_eq_sum_ite]
  decide +kernel

-- At `p = 5` both maps select no color and neither sum has a contribution.
example : finiteMZVColored 5 4 ![1, 2] colors = 0 ∧
    finiteMZVColored 5 4 (![1, 2] ∘ Fin.rev)
      (fun a => (colors a).map fun β i => a - β (Fin.rev i)) = 0 := by
  simp only [finiteMZVColored_eq_sum_ite]
  decide +kernel

-- At the nonunit residue `0 mod 3`, the tuple `(1)` reflects to `(2)`.
-- The weight is zero, so each tuple contributes `1`.
example : finiteMZVColored 3 3 ![0] (fun _ => some ![1]) = 1 ∧
    finiteMZVColored 3 3 (![0] ∘ Fin.rev)
      (fun a => (some (![1] : Fin 1 → ZMod 3)).map fun β i => a - β (Fin.rev i)) = 1 := by
  simp only [finiteMZVColored_eq_sum_ite]
  decide +kernel

-- With the empty index the sole positive, increasing tuple is empty, so its product is `1`.
example : finiteMZVColored 3 2 (fun _ : Fin 0 => 0) (fun _ => some (fun _ => 0)) = 1 ∧
    finiteMZVColored 3 2 ((fun _ : Fin 0 => 0) ∘ Fin.rev)
      (fun a => (some (fun _ : Fin 0 => (0 : ZMod 2))).map fun β i => a - β (Fin.rev i)) = 1 := by
  simp only [finiteMZVColored_eq_sum_ite]
  decide +kernel

-- Client of the eventual theorem at level `4` and weight `3`.
example : ∀ᶠ p in atTop, p.Prime →
    finiteMZVColored p 4 ![1, 2] colors = (-1) ^ (∑ i, (![1, 2] : Fin 2 → ℕ) i) *
      finiteMZVColored p 4 (![1, 2] ∘ Fin.rev)
        (fun a => (colors a).map fun β i => a - β (Fin.rev i)) :=
  finiteMZVColored_eq_neg_one_pow_mul_reverse (by decide) ![1, 2] colors
