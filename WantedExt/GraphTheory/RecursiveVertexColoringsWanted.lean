/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import MathlibExt.Computability.TuringMachine.Recursive.Equiv

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GraphTheory.RecursiveVertexColoringsWanted

/-- **Recursive vertex colorings.** For a vertex set `V ⊆ ℕ` and an integer `k ≥ 1`,
a graph on `V` is recursively `k`-colorable when there exists a total computable function
`f : ℕ → ℕ` assigning every vertex a color in `{1, …, k}` and assigning distinct colors
to adjacent vertices. The returned proposition records this definition; computability
concerns the color-selection function itself.

Source: W. Gasarch, *A survey of recursive combinatorics*,
*Handbook of Recursive Mathematics*, vol. 2 (1998), §5.1, Definitions 5.2 and 5.6,
pp. 30–31 of the [author's copy](https://www.cs.umd.edu/~gasarch/papers/rcombsur.pdf). -/
def_wanted recursivelyKColorable (V : Set ℕ) (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) :
    {p : Prop // p ↔ ∃ f : ℕ → ℕ, Computable f ∧
      (∀ v : V, 1 ≤ f v.val ∧ f v.val ≤ k) ∧
      (∀ v w : V, G.Adj v w → f v.val ≠ f w.val)}

end MathlibExt.GraphTheory.RecursiveVertexColoringsWanted
