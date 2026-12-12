/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Countable.Defs

/-! # Combinatorial classes with finite size layers -/

namespace MetaMathlibExt

universe u

/-- **Combinatorial class.** The objects form an at most countable type `Obj`, and `size` assigns
an object a natural number. For every natural number `n`, the size-`n` layer, consisting of
those objects `x` with `size x = n`, is finite.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University
Press, 2009, Definition I.1, p. 16. -/
public structure CombinatorialClass where
  Obj : Type u
  countable_obj : Countable Obj
  size : Obj → ℕ
  finite_layer : ∀ n : ℕ, Finite {x : Obj // size x = n}

end MetaMathlibExt
