/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Graph.GomoryHuCuts

/-!
# Minimum s-t cuts of a set function

For a finite ground set `V` and a set function `f : Finset V → β` into a linearly
ordered abelian group, the minimum `s`-`t` cut value `λ_f(s, t)` is the value of a
minimizing cut, shared by every minimum cut. The minimum-cut and symmetric-function
predicates are reused from `Cslib.Algorithms.Lean.Graph.GomoryHuCuts`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Graph

/-- **Minimum s-t cut value of a set function.** Let `V` be finite with decidable equality
and `f : Finset V → β` take values in a linearly ordered abelian group. For distinct
`s, t ∈ V`, `λ_f(s, t)` is the value `f X` of a minimum `s`-`t` cut `X`, and every minimum
`s`-`t` cut `Y` satisfies `f Y = λ_f(s, t)`. A set `X` is a minimum cut when it contains
`s`, excludes `t`, and has value at most that of every other such set. The function is
symmetric exactly when `f (Finset.univ \ X) = f X` for every `X`; symmetry is not
required for the minimum-cut value to exist.

R. E. Gomory and T. C. Hu, "Multi-Terminal Network Flows", Journal of the Society for
Industrial and Applied Mathematics 9(4), 1961. A. Schrijver, "Combinatorial Optimization:
Polyhedra and Efficiency", Springer, 2003. -/
def_wanted minSTCutValueWanted {V β : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    (f : Finset V → β) (s t : V) (hst : s ≠ t) :
    {v : β // (∃ X, IsMinimumSTCut f s t X ∧ f X = v ∧
      ∀ Y, IsMinimumSTCut f s t Y → f Y = v) ∧
      (IsSymmetricSetFunction f ↔ ∀ X, f (Finset.univ \ X) = f X)}

end Cslib.Algorithms.Lean.Graph
