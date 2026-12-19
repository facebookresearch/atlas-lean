/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace MathlibExt.GroupTheory.FreeProductFiniteCyclicAbelianizationWanted

/-- **Abelianization of a free product of two finite cyclic groups.** For natural numbers
`m, n > 1`, the abelianization of `(ℤ/m) ∗ (ℤ/n)` is isomorphic to `(ℤ/m) × (ℤ/n)` and has
order `m * n`. Natural moduli represent the positive integers in the statement; each cyclic
factor is the additive group of `ZMod`, written multiplicatively. The free product is indexed
by `Bool`, with the `m` factor at `true` and the `n` factor at `false`.

Source: Allen Hatcher, *Algebraic Topology*, Cambridge University Press (2002), Chapter 1,
§1.2, Example 1.24, p. 48,
https://pi.math.cornell.edu/~hatcher/AT/ATch1.pdf. -/
public theorem_wanted freeProductFiniteCyclicAbelianization_holds
    (m n : ℕ) (_hm : 1 < m) (_hn : 1 < n) :
    let G := Monoid.CoprodI (fun b : Bool => Multiplicative (ZMod (if b then m else n)))
    Nonempty (Group.Abelianization G ≃*
      (Multiplicative (ZMod m) × Multiplicative (ZMod n))) ∧
      ENat.card (Group.Abelianization G) = (↑(m * n) : ℕ∞)

end MathlibExt.GroupTheory.FreeProductFiniteCyclicAbelianizationWanted
