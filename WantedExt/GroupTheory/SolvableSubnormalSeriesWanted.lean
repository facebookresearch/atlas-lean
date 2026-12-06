/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.SolvableSubnormalSeries

@[expose] public section

namespace MathlibExt.GroupTheory.SolvableSubnormalSeriesWanted

/-- **Solvability by a subnormal series with abelian factors.** A group `G` is solvable if
and only if it has a finite descending series from the whole group to the trivial subgroup,
with each successor normal in its predecessor and each quotient abelian. The `i`th derived
subgroup lies in the `i`th term of every such series. Truncating the derived series at a
trivial term gives such a series; truncation at its first trivial term is therefore shortest.
Repeated terms and length zero are allowed.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Chapter 6, "Solvable groups",
p. 90 and Proposition 6.10 with its proof, p. 92,
https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
public theorem_wanted isSolvable_iff_exists_abelian_subnormal_series (G : Type*) [Group G] :
    (Group.IsSolvable G ↔ ∃ n : ℕ, Nonempty (AbelianSubnormalSeries G n)) ∧
      (∀ (n : ℕ) (S : AbelianSubnormalSeries G n) (i : Fin (n + 1)),
        Subgroup.derivedSeries G i ≤ S.term i) ∧
      (∀ (n : ℕ), Subgroup.derivedSeries G n = ⊥ →
        ∃ S : AbelianSubnormalSeries G n,
          ∀ i : Fin (n + 1), S.term i = Subgroup.derivedSeries G i)

end MathlibExt.GroupTheory.SolvableSubnormalSeriesWanted
