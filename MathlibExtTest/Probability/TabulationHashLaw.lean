/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.TabulationHashLaw
import Mathlib.Tactic

/-!
# Exact fibers on a two-by-two key rectangle

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.5, Definition 3.31 and Proposition 3.33, p. 72, distinguish
the fixed-key uniformity requirement from the polynomial example. This test uses XOR tables.
-/

open Finset MathlibExt.Probability.TabulationHashLaw

namespace MathlibExtTest.TabulationHashLaw

/-- **Four cells, sixteen seeds, eight outputs.** With two positions and two characters,
the four different keys of the full rectangle use every cell exactly twice. Exhausting all
cell tables gives two preimages for *every* even-parity target and zero for every odd one.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.5, Definition 3.31, p. 72, prescribes all patterns uniformly.
The enumeration here tests an explicit obstruction for the tabulation construction. -/
public theorem four_keys :
    let k (j : Bool × Bool) (i : Bool) := if i then j.1 else j.2
    Function.Injective k ∧ (∀ i a, (univ.filter fun j ↦ k j i = a).card = 2) ∧
    (univ.image (hash k)).card = 8 ∧ ∀ t : Bool × Bool → ZMod 2,
      (univ.filter fun s ↦ hash k s = t).card = if (∑ j, t j) = 0 then 2 else 0 := by
  intro k; exact ⟨by intro a b; exact (by decide : ∀ a b, k a = k b → a = b) a b,
    by decide, by decide +kernel, by decide +kernel⟩

example (s : Fin 0 × Bool → ZMod 2) (j : Unit) : hash (fun _ : Unit ↦ Fin.elim0) s j = 0 := by
  simp [MathlibExt.Probability.TabulationHashLaw.hash]

end MathlibExtTest.TabulationHashLaw
