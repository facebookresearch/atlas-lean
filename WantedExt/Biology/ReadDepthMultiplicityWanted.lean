/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Assembly.LanderWaterman
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Sort

/-! # Read-depth multiplicity of assembly-graph contigs -/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.ReadDepthMultiplicityWanted

open Filter Topology Cslib.Bioinformatics.Assembly.LanderWaterman

/-- Collapsed depth at a contig base, summing coverage over its `k` genomic copies.
A read covering several copy positions contributes once at each position. -/
def contigDepth {G N k : ℕ} (L : ℕ) (starts : Fin N → Fin G)
    (p : Fin k → Fin G) : ℕ :=
  ∑ c, depth L starts (p c)

/-- Median of the collapsed depths along a contig: the middle sorted depth for odd length,
the mean of the two middle depths for positive even length, and zero for an empty contig. -/
noncomputable def medianContigDepth {G N k ℓ : ℕ} (L : ℕ) (starts : Fin N → Fin G)
    (pos : Fin ℓ → Fin k → Fin G) : ℝ :=
  let sorted := (List.ofFn fun i => contigDepth L starts (pos i)).insertionSort (· ≤ ·)
  ((sorted.getD ((ℓ - 1) / 2) 0 : ℝ) + sorted.getD (ℓ / 2) 0) / 2

/-- Read-depth multiplicity for a haploid genome with replicons present once per cell,
in the finite circular Lander–Waterman model. Experiment `n` has a nonempty genome of
`G n` bases, `N n` independent uniform read starts, and read length `L n ≤ G n`.
A nonempty contig has `ℓ n` bases and collapses `k ≥ 1` copies, whose base positions
are `pos n i c`. Single-copy expected depth is `D n = N n * L n / G n` and grows
without bound. The expected collapsed depth of every contig base is `k * D n`.

If the single-copy depth estimate `Dhat / D` tends to one and the median contig depth
`d / D - k` tends to zero in probability, then `round (d / Dhat) = k` with probability
tending to one. Convergence in probability is expressed by vanishing normalized counts
of deviations of at least each positive `ε`; all statistics have finite sample spaces.
The median uses the mean of the two middle values for even contig length.

The whole-assembly median is only a heuristic baseline: a majority of single-copy
positions is needed to estimate `D`; a majority of collapsed two-copy positions instead
gives a baseline near `2D`. Replicons present in `r` copies give depth near `r * k * D`,
so depth alone identifies the product. Graph connections provide additional evidence.

Sources: R. R. Wick, L. M. Judd, C. L. Gorrie and K. E. Holt,
"Unicycler: Resolving bacterial genome assemblies from short and long sequencing reads",
PLoS Comput. Biol. 13 (2017), e1005595, Design and implementation, "Multiplicity",
https://doi.org/10.1371/journal.pcbi.1005595; E. S. Lander and M. S. Waterman,
"Genomic mapping by fingerprinting random clones: a mathematical analysis",
Genomics 2 (1988), 231–239, https://doi.org/10.1016/0888-7543(88)90007-9. -/
public theorem_wanted round_medianContigDepth_div_eq_multiplicity
    (k : ℕ) (hk : 0 < k) (G N L ℓ : ℕ → ℕ)
    (hG : ∀ n, 0 < G n) (hL : ∀ n, L n ≤ G n) (hℓ : ∀ n, 0 < ℓ n)
    (pos : ∀ n, Fin (ℓ n) → Fin k → Fin (G n))
    (D : ℕ → ℝ) (hD : ∀ n, D n = (N n : ℝ) * L n / G n)
    (hcoverage : Tendsto D atTop atTop)
    (Dhat : ∀ n, (Fin (N n) → Fin (G n)) → ℝ) :
    (∀ n (i : Fin (ℓ n)), (∑ starts : Fin (N n) → Fin (G n),
        (contigDepth (L n) starts (pos n i) : ℝ)) / (G n : ℝ) ^ N n = k * D n) ∧
      ((∀ ε > 0, Tendsto (fun n => normalizedCount (Finset.univ.filter fun starts =>
          ε ≤ |Dhat n starts / D n - 1|)) atTop (𝓝 0)) →
        (∀ ε > 0, Tendsto (fun n => normalizedCount (Finset.univ.filter
          fun starts : Fin (N n) → Fin (G n) =>
            ε ≤ |medianContigDepth (L n) starts (pos n) / D n - k|)) atTop (𝓝 0)) →
        Tendsto (fun n => normalizedCount (Finset.univ.filter fun starts =>
          round (medianContigDepth (L n) starts (pos n) / Dhat n starts) = k))
          atTop (𝓝 1))

end WantedExt.Biology.ReadDepthMultiplicityWanted
