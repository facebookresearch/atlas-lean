/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Every subshift is determined by its forbidden patterns
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Dynamics.SymbolicDynamics.Basic

@[expose] public section

namespace MathlibExt.TheoryOfComputation.SubshiftForbiddenPatternsWanted

open SymbolicDynamics.FullShift

/-!
# Every subshift is determined by its forbidden patterns

Over a countable group with a finite alphabet, every subshift `X` is the set of
configurations avoiding the patterns that never appear in it: `X` is the Mathlib
subshift `MulSubshift.ofForbidden` of its non-appearing patterns. This is the
converse of the forbidden-pattern construction, which builds a subshift from any
family of patterns; here every subshift is shown to arise this way.
-/

/-- Every subshift over a countable group with a finite discrete alphabet is the
subshift of configurations avoiding the patterns that do not appear in it: `X`
equals `MulSubshift.ofForbidden` applied to the set of patterns `p` for which no
shift `mulShift g x` of any configuration `x` of `X` lies in the cylinder
`cylinder p.support p.config` of `p`, that is, agrees with `p` on its support. The
alphabet is assumed inhabited (hence nonempty), as required by Mathlib's `Pattern`.

Source: T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem:
old and new*, arXiv:1707.08898v2, §2.6. -/
public theorem_wanted subshift_eq_ofForbidden_notAppearing {G A : Type*} [Group G]
    [Countable G] [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
    (X : MulSubshift A G) :
    X.carrier =
      (MulSubshift.ofForbidden
        {p : Pattern A G |
          ∀ x ∈ X.carrier, ∀ g : G, mulShift g x ∉ cylinder p.support p.config}).carrier

end MathlibExt.TheoryOfComputation.SubshiftForbiddenPatternsWanted
