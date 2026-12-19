/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.TranslatedDifferenceHashLaws
import Mathlib.Tactic

/-!
# Unequal-alphabet bias and the parity contrast for translated squares

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.2, Definition 3.21, p. 64, describes the uniform pair benchmark.
These exact finite profiles and seed counts check the distinct translation experiment.
-/

open Finset MathlibExt.Probability.TranslatedDifferenceHashLaws

namespace MathlibExtTest.TranslatedDifferenceHashLaws

/-- **A biased translation family from five input symbols to two outputs.**
Let the base function be one only at zero. Each nonzero input displacement has three
zero differences and two unit differences. At inputs zero and one the equal-output atom
has mass $3/10$, the mixed atom $1/5$; the collision rate is $3/5$, rather than $1/2$.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.6, Problem 3.4, p. 74, defines an upper atom tolerance. The
nonconstant profile and the $1/20$ excess over the uniform $1/4$ atom are checked here. -/
public theorem spike :
    let f (z : ZMod 5) : ZMod 2 := if z = 0 then 1 else 0
    (∀ d, d ≠ 0 → profile f d 0 = 3 ∧ profile f d 1 = 2) ∧
    atom f 0 1 0 0 = 3 / 10 ∧ atom f 0 1 0 1 = 1 / 5 ∧
    (univ.filter fun s ↦ translate f s 0 = translate f s 1).card = 6 ∧ (3 / 10 : ℚ) - 1 / 4 = 1 / 20 := by
  decide +kernel

/-- **Exhaustive odd and binary square checks.**
Over five elements each distinct-input ordered target pair has mass $1/25$. Over two
elements, at inputs zero and one equal targets never occur, and the mixed atom $(0,1)$ has
mass $1/2$ rather than $1/4$: an absence of collisions does not imply independence.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.2, Proposition 3.24, p. 65, concerns affine functions with
all slopes. These square-translation seed counts are enumerated independently here. -/
public theorem squares :
    (∀ x y : ZMod 5, x ≠ y → ∀ a b, atom (fun z : ZMod 5 ↦ z ^ 2) x y a b = 1 / 25) ∧
    atom (fun z : ZMod 2 ↦ z ^ 2) 0 1 0 0 = 0 ∧ atom (fun z : ZMod 2 ↦ z ^ 2) 0 1 0 1 = 1 / 2 := by
  decide +kernel

end MathlibExtTest.TranslatedDifferenceHashLaws
