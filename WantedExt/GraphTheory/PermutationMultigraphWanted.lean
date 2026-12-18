/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Logic.Equiv.Defs
public import MathlibExt.Combinatorics.RotationMap

@[expose] public section

namespace MathlibExt.GraphTheory.PermutationMultigraphWanted

/-- **Permutation multigraph of a family of permutations (Schreier-type graph).** Given a finite
type `V` and a family `σ : K → Equiv.Perm V` of permutations of `V` indexed by a finite type `K`,
the permutation multigraph is the `2 * Fintype.card K`-regular multigraph on `V` with edge labels
`K × Bool` (`true` for `+`, `false` for `-`): its rotation map sends `(v, (k, true))` to
`((σ k) v, (k, false))` and `(v, (k, false))` to `((σ k).symm v, (k, true))`. Thus the label
`(k, +)` at `v` leads to `σ k v`, the label `(k, -)` leads to `(σ k).symm v`, and the rotation map
pairs `(v, (k, +))` with `(σ k v, (k, -))` (S. Hoory, N. Linial and A. Wigderson, *Expander graphs
and their applications*, Bull. Amer. Math. Soc. 43 (2006)). Remark: for every `S : Finset V`,
`G.crossingDarts S` is then twice the sum over `k` of the number of `v ∈ S` with `(σ k) v ∉ S`;
this count follows from the rotation clauses above. -/
public def_wanted permutationMultigraph {V K : Type*} [Fintype V] [Fintype K]
    (σ : K → Equiv.Perm V) :
    { G : MathlibExt.Combinatorics.RotationMap V (K × Bool) //
      (∀ v k, G.rot (v, (k, true)) = ((σ k) v, (k, false))) ∧
      (∀ v k, G.rot (v, (k, false)) = ((σ k).symm v, (k, true))) }

end MathlibExt.GraphTheory.PermutationMultigraphWanted
