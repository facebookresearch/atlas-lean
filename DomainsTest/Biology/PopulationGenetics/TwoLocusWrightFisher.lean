/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.TwoLocusWrightFisher
import Mathlib.Tactic.NormNum

/-!
# Tests for the two-locus haploid Wright–Fisher chain

With selection coefficients $s_j = s_k = 1$, the chromosome $PP$ has fitness
$(3 / 2) (3 / 2) = 9 / 4$ and the chromosome $PQ$ has fitness $(3 / 2) (1 / 2) = 3 / 4$. In a
population of two chromosomes, both $PP$, the frequency of $PP$ is $1$ and that of $QQ$ is $0$.
-/

namespace DomainsTest.Biology.PopulationGenetics.TwoLocusWrightFisher

open WantedExt.Biology.TwoLocusWrightFisherWanted

example : haploidFitness 1 1 (true, true) = 9 / 4 := by
  norm_num [haploidFitness]

example : haploidFitness 1 1 (true, false) = 3 / 4 := by
  norm_num [haploidFitness]

example :
    censusFreq 1 ⟨fun g => if g = (true, true) then 2 else 0, by decide⟩ (true, true) = 1 := by
  norm_num [censusFreq]

example :
    censusFreq 1 ⟨fun g => if g = (true, true) then 2 else 0, by decide⟩ (false, false) = 0 := by
  norm_num [censusFreq]

end DomainsTest.Biology.PopulationGenetics.TwoLocusWrightFisher
