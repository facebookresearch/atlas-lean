/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.FractionalCopyNumber
public import Mathlib.Order.Filter.Extr

/-!
# Constrained allele-specific copy-number factorization (D-CACF)

For `m` segments (clusters of `ℓ s` genomic positions), `n` clones (clone `1` normal diploid)
and `k` samples, let `F^A` and `F^B` be the `m × k` allele-specific fractional copy-number
matrices, `A` and `B` non-negative integer `m × n` allele-specific copy-number matrices, and
`U` an `n × k` clone-proportion matrix with columns in the probability simplex. In exact form
the allele-specific copy-number factorization (ACF) problem asks for `A`, `B`, `U` with
`F^A = AU` and `F^B = BU`: entrywise, `FA s p = X.fractionalCopyNumberA s p` and
`FB s p = X.fractionalCopyNumberB s p` for the copy-number mixture
(`Domains.Biology.CancerGenomics.FractionalCopyNumber.CopyNumberMixture`) `X` with `X.a = A`,
`X.b = B` and clone proportions `(X.u p).weights`. The observed inputs `FA` and `FB` are the
allele-specific fractional copy numbers that
`CopyNumberMixture.fractionalCopyNumber_eq_of_readDepthRatio` identifies from read-depth ratios
and B-allele frequencies; as nonnegative weighted sums of copy counts they are entrywise
nonnegative (`hFA`, `hFB`).

**Problem D-CACF** (`dcacfSolution`): given `F^A`, `F^B`, `n`, a maximum total copy number
`cmax`, a minimum clone proportion `umin` and `θ ∈ {1, 2}` (`θ = 2` after a whole-genome
duplication), minimize `D = ‖F^A - AU‖ + ‖F^B - BU‖` (`dcacfObjective`), where
`‖F^A - AU‖ = ∑ s, ∑ p, (ℓ s : ℝ) * |f^A s p - ∑ i, a s i * u i p|`
(`dcacfAlleleDeviation`), subject to (`dcacfFeasible`):

* `a s i + b s i ≤ cmax` for all segments `s` and clones `i`;
* `u i p ≥ umin` or `u i p = 0` for every tumour clone `i` and sample `p`;
* for every segment `s`, either `a s i ≥ θ` for all tumour clones `i` or `a s i ≤ θ` for
  all tumour clones `i`, and the same for `b s i` (no allele is amplified in one tumour clone
  and deleted in another).

Clone `1` of the source is index `0` (`X.normal = 0`, with `n ≥ 1` via `NeZero n`, since the
source numbers `n` clones starting at clone `1`; `CopyNumberMixture.a_normal` and
`CopyNumberMixture.b_normal` make that clone diploid), and the columns of `U` in the
probability simplex are the mixture's `StdSimplex` weights. Segment and sample sets are
nonempty (`NeZero m`, `NeZero k`); segment lengths are positive counts of genomic positions
(`hℓ`), coerced to reals in the objective. The bound `2 ≤ cmax` (`hcmax`) is the source's
implicit condition from the diploid normal clone (whose total copy number is `2`; the source's
default is `cmax = 12`), and `θ ∈ {1, 2}` is an input condition (`hθ`): with these, the
all-diploid mixture concentrated on the normal clone is feasible, and a minimizer exists since
`A` and `B` range over finitely many choices while the admissible clone proportions form a
compact set on which the continuous objective attains its minimum.

## References

* S. Zaccaria and B. J. Raphael, "Accurate quantification of copy-number aberrations and
  whole-genome duplications in multi-sample tumor sequencing data", Nature Communications 11
  (2020), 4301, Methods, Problems 1–2 and Supplementary Methods 4–5,
  <https://doi.org/10.1038/s41467-020-17967-y> (open access: PMC7468132).
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.ConstrainedAlleleSpecificCopyNumberFactorizationWanted

open Domains.Biology.CancerGenomics.FractionalCopyNumber

/-- Length-weighted `ℓ¹` deviation `∑ s, ∑ p, (ℓ s : ℝ) * |F s p - fPred s p|` of observed
allele-specific fractional copy numbers `F` from predicted ones `fPred`, for `m` segments of
`ℓ s` genomic positions and `k` samples. With `fPred` a mixture's allele-specific fractional
copy numbers this is the source's `‖F - AU‖`. -/
def dcacfAlleleDeviation {m k : ℕ} (ℓ : Fin m → ℕ) (F : Matrix (Fin m) (Fin k) ℝ)
    (fPred : Fin m → Fin k → ℝ) : ℝ :=
  ∑ s, ∑ p, (ℓ s : ℝ) * |F s p - fPred s p|

/-- The D-CACF objective `D = ‖F^A - AU‖ + ‖F^B - BU‖` (`dcacfAlleleDeviation` on each allele)
of the copy-number mixture `X` against the observed allele-specific fractional copy-number
matrices `FA` and `FB`, for `m` segments of `ℓ s` genomic positions and `k` samples. The
predicted matrices are `X.fractionalCopyNumberA` and `X.fractionalCopyNumberB`, whose entries
are the `∑ i, a s i * u i p` and `∑ i, b s i * u i p` of the source. -/
def dcacfObjective {m n k : ℕ}
    (ℓ : Fin m → ℕ) (FA FB : Matrix (Fin m) (Fin k) ℝ)
    (X : CopyNumberMixture (Fin m) (Fin n) (Fin k)) : ℝ :=
  dcacfAlleleDeviation ℓ FA (fun s p => X.fractionalCopyNumberA s p) +
    dcacfAlleleDeviation ℓ FB (fun s p => X.fractionalCopyNumberB s p)

/-- Feasibility for Problem D-CACF: the normal clone is clone `1` (index `0`); every segment
`s` and clone `i` satisfy the maximum total copy number `a s i + b s i ≤ cmax`; every tumour
clone's proportion in every sample is `0` or at least `umin`; and on every segment each allele
is either `≥ θ` in all tumour clones or `≤ θ` in all tumour clones. -/
def dcacfFeasible {m n k : ℕ} [NeZero n]
    (X : CopyNumberMixture (Fin m) (Fin n) (Fin k))
    (cmax : ℕ) (umin : ℝ) (θ : ℕ) : Prop :=
  X.normal = 0 ∧
  (∀ s i, X.a s i + X.b s i ≤ cmax) ∧
  (∀ i ≠ X.normal, ∀ p, (X.u p).weights i = 0 ∨ umin ≤ (X.u p).weights i) ∧
  (∀ s, (∀ i ≠ X.normal, θ ≤ X.a s i) ∨ (∀ i ≠ X.normal, X.a s i ≤ θ)) ∧
  (∀ s, (∀ i ≠ X.normal, θ ≤ X.b s i) ∨ (∀ i ≠ X.normal, X.b s i ≤ θ))

/-- **Distance-based constrained allele-specific copy-number factorization (D-CACF).** Given,
for `m ≥ 1` segments of `ℓ s` genomic positions (`hℓ`: each positive), `n ≥ 1` clones and
`k ≥ 1` samples, the observed allele-specific fractional copy-number matrices `FA`, `FB`
(`hFA`, `hFB`: entrywise nonnegative), a maximum total copy number `cmax` (`hcmax`: `2 ≤ cmax`,
the source's implicit condition from the diploid normal clone), a minimum clone proportion
`umin` and `θ ∈ {1, 2}` (`hθ`; `θ = 2` after a whole-genome duplication), a D-CACF solution
is a copy-number mixture `X`
(`Domains.Biology.CancerGenomics.FractionalCopyNumber.CopyNumberMixture` on `Fin m`, `Fin n`,
`Fin k`, so `X.a` and `X.b` are the integer allele-specific copy-number matrices `A` and `B`
and `(X.u p).weights` the clone proportions of sample `p`) that is feasible (`dcacfFeasible`:
clone `1` — index `0` — is the normal diploid clone; `a s i + b s i ≤ cmax`; each tumour
clone's proportion in each sample is `0` or at least `umin`; and on every segment each allele
is either `≥ θ` in all tumour clones or `≤ θ` in all tumour clones) and minimizes the objective
`D = ‖F^A - AU‖ + ‖F^B - BU‖` (`dcacfObjective`) over all feasible mixtures.

Source: S. Zaccaria and B. J. Raphael, "Accurate quantification of copy-number aberrations and
whole-genome duplications in multi-sample tumor sequencing data", Nature Communications 11
(2020), 4301, Methods, Problems 1–2, https://doi.org/10.1038/s41467-020-17967-y (open access:
PMC7468132). -/
public def_wanted dcacfSolution {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]
    (ℓ : Fin m → ℕ) (hℓ : ∀ s, 0 < ℓ s)
    (FA FB : Matrix (Fin m) (Fin k) ℝ)
    (hFA : ∀ s p, 0 ≤ FA s p) (hFB : ∀ s p, 0 ≤ FB s p)
    (cmax : ℕ) (hcmax : 2 ≤ cmax) (umin : ℝ) (θ : ℕ) (hθ : θ = 1 ∨ θ = 2) :
    {X : CopyNumberMixture (Fin m) (Fin n) (Fin k) //
      dcacfFeasible X cmax umin θ ∧
      IsMinOn (fun X => dcacfObjective ℓ FA FB X)
        {Y | dcacfFeasible Y cmax umin θ} X}

end WantedExt.Biology.ConstrainedAlleleSpecificCopyNumberFactorizationWanted
