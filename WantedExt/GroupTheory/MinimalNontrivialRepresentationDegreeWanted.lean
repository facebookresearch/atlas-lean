/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.FDRep

/-!
# Minimal nontrivial complex representation degree and quasirandom groups
-/

@[expose] public section

universe u

namespace MathlibExt.GroupTheory.MinimalNontrivialRepresentationDegreeWanted

/-- **Quasirandom group.** A group `G` is `D`-quasirandom, for a real threshold `D`, if every
nontrivial finite-dimensional complex representation of `G` has dimension at least `D`. -/
def IsQuasirandom (G : Type u) [Group G] (D : ℝ) : Prop :=
  ∀ V : FDRep ℂ G, ¬ Representation.IsTrivial V.ρ → D ≤ (Module.finrank ℂ V : ℝ)

/-- The minimal nontrivial complex representation degree of a finite group `G` of order at
least two, together with its defining conditions: the degree is attained by a nontrivial
finite-dimensional complex representation and bounds below the dimension of every such
representation. It is also attained by a nontrivial irreducible representation, so restricting
the minimum to these representations gives the same degree. Nontriviality means that some
group element acts differently from the identity. For every real `D ≥ 1`, the group is
`D`-quasirandom exactly when its degree, cast to `ℝ`, is at least `D`.

Source: W. T. Gowers, *Quasirandom groups*, Combin. Probab. Comput. 17(3) (2008), 363–387,
Section 3, https://doi.org/10.1017/s0963548307008826. -/
public def_wanted minimalNontrivialRepresentationDegree
    (G : Type u) [Group G] [Finite G] (hG : 2 ≤ Nat.card G) :
    {n : ℕ //
      (∃ V : FDRep ℂ G, ¬ Representation.IsTrivial V.ρ ∧ Module.finrank ℂ V = n) ∧
      (∀ V : FDRep ℂ G, ¬ Representation.IsTrivial V.ρ → n ≤ Module.finrank ℂ V) ∧
      (∃ V : FDRep ℂ G, ¬ Representation.IsTrivial V.ρ ∧
        Representation.IsIrreducible V.ρ ∧ Module.finrank ℂ V = n) ∧
      (∀ D : ℝ, 1 ≤ D → (IsQuasirandom G D ↔ D ≤ (n : ℝ)))}

end MathlibExt.GroupTheory.MinimalNontrivialRepresentationDegreeWanted
