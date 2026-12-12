/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Ewens
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Poisson approximation of the small allele counts of the Ewens sampling formula

In a sample of `n` genes drawn from the Ewens sampling formula with parameter `θ > 0`
(`MathlibExt.Biology.PopulationGenetics.Ewens.ewensProb`), let `C_j^{(n)}` be the number of
alleles carried by exactly `j` genes. Arratia, Barbour and Tavaré (1992) compared the small
counts `(C₁^{(n)}, …, C_b^{(n)})` with independent Poisson variables `Z₁, …, Z_b` of means
`θ / j`, which they construct on one probability space by the Feller coupling, and bounded the
total variation distance between the two laws by a constant multiple of `b / n`.

## Main definitions

* `smallCounts`: the counts `(C₁, …, C_b)` of an allelic partition.
* `ewensSmallCountLaw`: their law under the Ewens sampling formula.
* `poissonCountLaw`: the law of independent Poisson variables with means `θ / j`.

## Main statements

* `tvDist_ewensSmallCountLaw_le`: the Arratia–Barbour–Tavaré bound
  `d_TV ≤ c(θ) b / n` for `1 ≤ b ≤ n`.

## References

* R. Arratia, A. D. Barbour and S. Tavaré, *Poisson process approximations for the Ewens
  sampling formula*, Ann. Appl. Probab. 2 (1992), 519–535,
  https://doi.org/10.1214/aoap/1177005647.
* R. Arratia, A. D. Barbour and S. Tavaré, *Logarithmic Combinatorial Structures: A
  Probabilistic Approach*, European Mathematical Society, Zürich, 2003, Chapter 5.
* S. Tavaré, *The magical Ewens sampling formula*, Bull. Lond. Math. Soc. 53 (2021),
  1563–1582, Section 4, https://doi.org/10.1112/blms.12537.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WantedExt.Biology.EwensFellerCouplingWanted

open MathlibExt.Biology.PopulationGenetics.Ewens (ewensProb)

/-- The small allele counts `(C₁, …, C_b)` of an allelic partition `π` of `n`, where `C_j` is
the number of alleles carried by exactly `j` genes, the multiplicity of `j` among the parts of
`π`; the coordinate `j : Fin b` holds `C_{j+1}`. -/
def smallCounts (b : ℕ) {n : ℕ} (π : n.Partition) : Fin b → ℕ :=
  fun j => π.parts.count ((j : ℕ) + 1)

/-- The law of the small allele counts `(C₁^{(n)}, …, C_b^{(n)})` when the allelic partition
of a sample of `n` genes follows the Ewens sampling formula with parameter `θ`
(`ewensProb θ`). -/
noncomputable def ewensSmallCountLaw (θ : ℝ≥0) (n b : ℕ) : Measure (Fin b → ℕ) :=
  ∑ π : n.Partition, ENNReal.ofReal (ewensProb (θ : ℝ) π) • Measure.dirac (smallCounts b π)

/-- The law of independent Poisson variables `Z₁, …, Z_b` with `Z_j` of mean `θ / j`; the
coordinate `j : Fin b` holds `Z_{j+1}`. -/
noncomputable def poissonCountLaw (θ : ℝ≥0) (b : ℕ) : Measure (Fin b → ℕ) :=
  Measure.pi fun j : Fin b => poissonMeasure (θ / ((j : ℕ) + 1 : ℝ≥0))

/-- **Arratia–Barbour–Tavaré bound for the Ewens sampling formula.** For every `θ > 0` there
is a constant `c` such that, for every sample size `n` and every `1 ≤ b ≤ n`, the total
variation distance between the law of the small allele counts `(C₁^{(n)}, …, C_b^{(n)})` under
the Ewens sampling formula with parameter `θ` (`ewensSmallCountLaw θ n b`) and the law of
independent Poisson variables `Z₁, …, Z_b` with means `θ / j` (`poissonCountLaw θ b`) is at
most `c b / n`. Mathlib's `tvDist` is twice the supremum over events `A` of `|P(A) - Q(A)|`,
the distance of the source; the factor two is absorbed in `c`.

Source: R. Arratia, A. D. Barbour and S. Tavaré, *Poisson process approximations for the
Ewens sampling formula*, Ann. Appl. Probab. 2 (1992), 519–535,
https://doi.org/10.1214/aoap/1177005647, proved with the Feller coupling; restated as
`d_TV(L(C₁(n), …, C_b(n)), L(Z₁, …, Z_b)) = O(b / n)` for `b = b_n ≤ n` in S. Tavaré, *The
magical Ewens sampling formula*, Bull. Lond. Math. Soc. 53 (2021), 1563–1582, equation (13),
https://doi.org/10.1112/blms.12537. -/
theorem_wanted tvDist_ewensSmallCountLaw_le (θ : ℝ≥0) (hθ : 0 < θ) :
    ∃ c : ℝ, ∀ n b : ℕ, 1 ≤ b → b ≤ n →
      tvDist (ewensSmallCountLaw θ n b) (poissonCountLaw θ b) ≤ c * (b : ℝ) / (n : ℝ)

end WantedExt.Biology.EwensFellerCouplingWanted
