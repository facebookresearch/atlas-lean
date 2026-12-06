/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.GroupGrowth

@[expose] public section

namespace MathlibExt.GroupTheory.GroupGrowthFreeGroupWanted

/-- **Growth is bounded by the free group on the generators.** Let `P` be a generating family
of a group `G` indexed by a finite type `ι`. For every natural radius `r`, the closed word ball
for `P` has cardinality at most that of the radius-`r` ball in `FreeGroup ι` with its canonical
free basis. The latter is at most `(2 * Nat.card ι + 1) ^ r`, so every finite generating family
has at-most-exponential growth. The base counts two signs per generator and one padding symbol;
the bound includes radius zero and an empty generating family.

See Clara Löh, [*Geometric Group Theory*](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf),
Universität Regensburg, summer semester 2022, version of July 29, 2022,
Proposition 5.1.3(3). -/
theorem_wanted growth_le_freeGroup_growth {G ι : Type*} [Group G] [Finite ι]
    (P : Group.Generators G ι) (r : ℕ) :
    let Q := Group.Generators.ofFreeGroupHom (MonoidHom.id (FreeGroup ι)) Function.surjective_id
    P.growth r ≤ Q.growth r ∧ Q.growth r ≤ (2 * Nat.card ι + 1) ^ r

end MathlibExt.GroupTheory.GroupGrowthFreeGroupWanted
