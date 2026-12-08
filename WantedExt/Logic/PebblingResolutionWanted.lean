/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.CNF.Pebbling

@[expose] public section

namespace MathlibExt.Logic.PebblingResolutionWanted

open Cslib.Logic.LegacyPL.Pebbling

def HasBoundedResolutionRefutation (F : Formula) (size width : ℕ) : Prop :=
  ∃ π : List (Finset Lit),
    π.getLast? = some ∅ ∧
    π.length ≤ size ∧
    (∀ C ∈ π, C.card ≤ width) ∧
    ∀ i : Fin π.length,
      π[i.val] ∈ F ∨
        ∃ (x : ℕ) (C D : Finset Lit),
          insert (x, true) C ∈ π.take i.val ∧
          insert (x, false) D ∈ π.take i.val ∧
          (x, true) ∉ D ∧ (x, false) ∉ C ∧ π[i.val] = C ∪ D

/-- Pebbling formulas of finite directed acyclic graphs with a unique sink and in-degree
at most two have resolution refutations of size `O(n)` and width at most three. Substitution
by any nonconstant Boolean function of arity `ℓ` gives resolution refutations of size
`2^{O(ℓ)} n` and width `O(ℓ)`.

Size counts all lines, including input clauses, of a general resolution derivation with
reuse of earlier lines; width counts distinct literals. Each size and width bound holds
for the same refutation. The positive constants `A`, `K`, and `W` are uniform over all
vertex counts, graphs, arities, and functions. `Dag n` includes the graph hypotheses and
implies `n > 0`; `Block ℓ` witnesses both Boolean values and hence implies `ℓ > 0`.

Sources: E. Ben-Sasson, R. Impagliazzo, and A. Wigderson, "Near optimal separation of
tree-like and general resolution", Combinatorica 24 (2004), 585–603; J. Nordström,
"Pebble games, proof complexity, and time-space trade-offs", Logical Methods in Computer
Science 9 (2013), https://arxiv.org/abs/1307.3913.
-/
public theorem_wanted pebbling_resolution_bounds :
  ∃ A K W : ℕ, 0 < A ∧ 0 < K ∧ 0 < W ∧
    ∀ (n : ℕ) (G : Dag n),
      HasBoundedResolutionRefutation G.formula (A * n) 3 ∧
      ∀ (ℓ : ℕ) (f : Block ℓ),
        HasBoundedResolutionRefutation (f.substitute G.formula) (2 ^ (K * ℓ) * n) (W * ℓ)

end MathlibExt.Logic.PebblingResolutionWanted
