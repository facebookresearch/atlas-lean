/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.UniversalSeedCapacity
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Testing the capacity bound for universal, not pairwise independent, hashing

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, footnote 2 on p. 179, distinguishes these hypotheses. The finite
ternary family, exact intersection sizes and single-seed boundary below are diagnostics here. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace UniversalSeedCapacityTest

open MathlibExt.InformationTheory.UniversalSeedCapacity Finset

/-- **Nine keys with three seed labels attain capacity.** Distinct ternary seed partitions
intersect in one key at each pair of specified outputs. The constant-zero and constant-one
keys never collide, whereas the zero key and the slope-one key collide exactly once. On the
two constant keys the observed output pair is always $(0,1)$, not uniform on the nine pairs.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 6.3(3), p. 204, asks about pairwise collision counts and code
distance, not pairwise independence. This concrete attaining table is analyzed here. -/
theorem ternary :
    let E := fun (s : ZMod 3) (x : ZMod 3 × ZMod 3) ↦ x.1 + s*x.2
    Universal E ∧ (∀ s y, (bucket E s y).card = 3) ∧
      (∀ s t : ZMod 3, s ≠ t → ∀ y z, #{x | E s x = y ∧ E t x = z} = 1) ∧
      agreements E (0,0) (1,0) = 0 ∧ agreements E (0,0) (0,1) = 1 ∧
      #{s : ZMod 3 | E s (0,0) = 0 ∧ E s (1,0) = 1} = 3 := by
  intro E
  have hu : Universal E := (affine (F := ZMod 3)).1
  have hM : 2 ≤ Fintype.card (ZMod 3) := by decide
  have full : Fintype.card (ZMod 3 × ZMod 3) = Fintype.card (ZMod 3) * Fintype.card (ZMod 3) :=
    Fintype.card_prod _ _
  refine ⟨hu, fun s y ↦ ((capacity E hu hM).2 s).mp full y, ?_, ?_⟩
  · intro s t h y z; exact (orthogonal E hu hM full).1 s t h y z
  · dsimp only [E]; decide +kernel

-- With just one seed, four singleton buckets attain capacity although four does not divide one.
example : Universal (fun (_ : Unit) (x : Fin 4) ↦ x) ∧ ¬4 ∣ Fintype.card Unit := by
  constructor
  · intro x z hx; simp [agreements, hx]
  · decide

end UniversalSeedCapacityTest
