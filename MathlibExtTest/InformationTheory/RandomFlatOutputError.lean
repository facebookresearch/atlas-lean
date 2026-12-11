/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.RandomFlatOutputError
import Mathlib.Tactic.NormNum

/-!
# Random tables need not balance divisible fiber sizes

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Proposition 6.12, p. 175, is a high-probability result; the small
exact-mean examples here illustrate a different statistic. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

open MathlibExt.InformationTheory.RandomFlatOutputError MathlibExt.Probability.MarkovMixing

namespace RandomFlatOutputErrorTest

/-- **Divisibility does not eliminate expected error.** For two binary outputs, both five and
four equally likely source points give expected TV $3/16$. Although a balanced deterministic
table exists on four points, a uniform random table need not be balanced. With three inputs
and three outputs the expected empty fraction, hence expected TV, is $8/27$.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Proposition 6.12, p. 175, does not state these numerical means. They
are computed here from the central-atom formula, including the divisible cases. -/
theorem divisible :
    (mean (fun f : Fin 5 → Bool ↦ tvDist (mass f) (fun _ ↦ 1/2)) = 3/16) ∧
    (mean (fun f : Fin 4 → Bool ↦ tvDist (mass f) (fun _ ↦ 1/2)) = 3/16) ∧
    (mean (fun f : Fin 3 → Fin 3 ↦ tvDist (mass f) (fun _ ↦ 1/3)) = 8/27) := by
  have h := (expected_tv Bool 5 (by decide)).2
  have h' := (expected_tv Bool 4 (by decide)).2
  have h'' := (expected_tv (Fin 3) 3 (by decide)).2
  norm_num [atom, Nat.choose] at h h' h'' ⊢; exact ⟨h,h',h''⟩

/-- **Singleton boundaries.** One source point has mean distance $1-1/M$ for every nonempty
finite output alphabet. With a single output symbol the error is zero at every positive size.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Proposition 6.12, p. 175, gives a parameterized tail bound; these
boundary means follow from the exact expectation proved here. -/
theorem boundaries (Y : Type*) [Fintype Y] [Nonempty Y] [DecidableEq Y] (k : ℕ) (hk : 0 < k) :
    (mean (fun f : Fin 1 → Y ↦ tvDist (mass f) (fun _ ↦ (Fintype.card Y : ℝ)⁻¹)) =
      1 - (Fintype.card Y : ℝ)⁻¹) ∧
    (mean (fun f : Fin k → Unit ↦ tvDist (mass f) (fun _ ↦ 1)) = 0) := by
  refine ⟨?_, by simpa using (expected_tv Unit k hk).2⟩
  have h := (expected_tv Y 1 (by decide)).2
  by_cases he : Fintype.card Y = 1
  · simpa [he] using h
  · have hu : 1 / Fintype.card Y = 0 :=
      Nat.div_eq_of_lt (by have := Fintype.card_pos (α := Y); omega)
    simpa [hu, atom] using h

end RandomFlatOutputErrorTest
