/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.SymbolicDynamics.Basic

/-!
# Every subshift is determined by its forbidden patterns

Over a countable group with a finite inhabited discrete alphabet, every subshift is
exactly the configurations avoiding its non-appearing patterns. The reverse inclusion
uses closedness and finite-coordinate neighborhoods in the product topology.

Source: T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem:
old and new*, arXiv:1707.08898v2, §2.6.
-/

@[expose] public section

namespace MathlibExt.TheoryOfComputation.SubshiftForbiddenPatternsWanted

open SymbolicDynamics.FullShift

/-- Every subshift over a countable group with a finite discrete alphabet is the
subshift of configurations avoiding the patterns that do not appear in it: `X`
equals `MulSubshift.ofForbidden` applied to the set of patterns `p` for which no
shift `mulShift g x` of any configuration `x` of `X` lies in the cylinder
`cylinder p.support p.config` of `p`, that is, agrees with `p` on its support. The
alphabet is assumed inhabited (hence nonempty), as required by Mathlib's `Pattern`.

Source: T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem:
old and new*, arXiv:1707.08898v2, §2.6. -/
public theorem subshift_eq_ofForbidden_notAppearing {G A : Type*} [Group G]
    [Countable G] [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
    (X : MulSubshift A G) :
    X.carrier =
      (MulSubshift.ofForbidden
        {p : Pattern A G |
          ∀ x ∈ X.carrier, ∀ g : G, mulShift g x ∉ cylinder p.support p.config}).carrier
    := by
  classical
  ext x
  constructor
  · intro hx p hp g hpg
    exact hp x hx g hpg
  · intro hx
    by_contra hxX
    obtain ⟨U, V, hV, hUV⟩ := isOpen_pi_iff.mp X.isClosed.isOpen_compl x hxX
    let p := Pattern.fromConfig x U
    have hp : ∀ y ∈ X.carrier, ∀ g : G,
        mulShift g y ∉ cylinder p.support p.config := by
      intro y hy g hgp
      apply hUV ?_ (X.mapsTo g hy)
      intro i hi
      change i ∈ U at hi
      have hgi : mulShift g y i = x i := by
        simpa [p, Pattern.fromConfig, hi] using hgp i hi
      rw [hgi]
      exact (hV i hi).2
    exact hx p hp 1 (by
      intro i hi
      change i ∈ U at hi
      simp [p, Pattern.fromConfig, hi])

end MathlibExt.TheoryOfComputation.SubshiftForbiddenPatternsWanted
