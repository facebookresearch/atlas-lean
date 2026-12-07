/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Matroid.MatroidIntersection

/-! # Matroid union on finite subsets -/

namespace MathlibExt.Combinatorics.Matroid.MatroidUnionWanted

/-- **Matroid union.** For a finite family of matroids on a common ground set `E`, there
exists a matroid on `E` whose finite independent sets are exactly the unions of one independent
set from each constituent matroid. The ambient type need not be finite, and the constituent
independent sets need not be disjoint. The empty family is allowed.

Sources: J. Edmonds, "Minimum Partition of a Matroid into Independent Subsets",
Journal of Research of the National Bureau of Standards, Section B 69B (1965);
A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer (2003). -/
public theorem_wanted exists_matroid_union {α : Type*} (k : ℕ) (E : Set α)
    (M : Fin k → Matroid α) (hground : ∀ i, (M i).E = E) :
    ∃ U : Matroid α, U.E = E ∧
      ∀ I : Set α, I.Finite →
        (U.Indep I ↔ ∃ J : Fin k → Set α, (∀ i, (M i).Indep (J i)) ∧ I = ⋃ i, J i)

end MathlibExt.Combinatorics.Matroid.MatroidUnionWanted
