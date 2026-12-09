/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.GroupTheory.AlternatingSpectrumCompositionFactorsKourovka16Problem27Wanted

@[expose] public section

namespace MathlibExt.GroupTheory.FiniteGroupCompositionSeriesWanted

open MathlibExt.GroupTheory.AlternatingSpectrumCompositionFactorsKourovka16Problem27Wanted

/-- Every finite group has a composition series: a finite chain from the trivial subgroup to the
whole group, with each subgroup normal in the next and each successive quotient simple.
The length may be zero, as for the trivial group.

Sources: J. S. Milne, *Group Theory*, version 4.01 (2025), Chapter 6, "Subnormal Series", p. 87,
https://www.jmilne.org/math/CourseNotes/GT.pdf; R. Gardner, *Modern Algebra*, Section II.8,
"Normal and Subnormal Series: Proofs of Theorems" (February 1, 2018), Theorem II.8.4(i),
http://faculty.etsu.edu/gardnerr/5410/Beamer-Proofs/Proofs-II-8.pdf. -/
public theorem_wanted existsCompositionSeries (G : Type) [Group G] [Finite G] :
    ∃ (m : ℕ) (s : Fin (m + 1) → Subgroup G), IsCompositionSeries s

end MathlibExt.GroupTheory.FiniteGroupCompositionSeriesWanted
