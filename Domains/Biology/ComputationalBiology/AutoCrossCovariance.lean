/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The auto cross covariance transform of protein sequences

A protein of length `n` is encoded by `p` standardized amino-acid property scales, so that its
residue `i` has descriptor values `z j i` for the scales `j`. For a lag `l` with `1 ≤ l ≤ L < n`,
the auto covariance of a scale `j` and the cross covariance of two scales `j ≠ k` average the lagged
products `z j i * z k (i + l)` over the `n - l` pairs of residues `l` positions apart. The auto
cross covariance (ACC) vector collects these `p²L` numbers, one for each pair of scales and each
lag. Its length does not depend on `n`, so proteins of different lengths become points of one
Euclidean space.

## Main definitions

* `accVector`: the ACC vector of a protein, a point of `EuclideanSpace ℝ (Fin (p * p * L))`.

## References

* I. A. Doytchinova and D. R. Flower, "VaxiJen: a server for prediction of protective antigens,
  tumour antigens and subunit vaccines", *BMC Bioinformatics* 8 (2007), 4, Methods, "Auto cross
  covariance (ACC) pre-processing", Eqns. (1)–(2). https://doi.org/10.1186/1471-2105-8-4
-/

namespace Domains.Biology.ComputationalBiology.AutoCrossCovariance

/-- **Auto cross covariance transform of protein sequences** (Doytchinova and Flower 2007, Methods,
"Auto cross covariance (ACC) pre-processing", Eqns. (1)–(2)). Let a protein of length `n` be
encoded by `p` standardized amino-acid property scales (VaxiJen uses `p = 3` principal-property
`z`-scales), so that residue `i` has descriptor values `z 0 i, …, z (p - 1) i`; scales and residues
are numbered from `0`. For a lag `l` with
`1 ≤ l ≤ L < n`, the auto covariance of scale `j` and the cross covariance of scales `j ≠ k` are

`A j j l = (1 / (n - l)) * ∑ i < n - l, z j i * z j (i + l)` and
`C j k l = (1 / (n - l)) * ∑ i < n - l, z j i * z k (i + l)`,

the sums over the `n - l` pairs of residues `l` positions apart (residues `i + 1` and `i + l + 1`
in the numbering from `1`). The ACC vector `accVector L z` collects all `A j j l` and `C j k l` for
scales `j, k < p` and lags `1 ≤ l ≤ L`: its component of index `(j * p + k) * L + (l - 1)` is the
covariance of scales `j` and `k` at lag `l`, which is `A j j l` when `k = j`. It has exactly
`p * p * L = p²L` components whatever the sequence length `n` (for `p = 3` and `L = 5`, that is
`45`): it is a point of `EuclideanSpace ℝ (Fin (p * p * L))`, a type that does not depend on `n`,
so proteins of different lengths become points of one Euclidean space. A lag `l ≥ n`, outside the
range `l ≤ L < n`, has no pair of residues, and its component is `0`. -/
@[expose] public noncomputable def accVector (L : ℕ) {p n : ℕ} (z : Fin p → Fin n → ℝ) :
    EuclideanSpace ℝ (Fin (p * p * L)) :=
  WithLp.toLp 2 fun c ↦ ((n - (c.modNat + 1 : ℕ) : ℕ) : ℝ)⁻¹ *
    ∑ i : Fin (n - (c.modNat + 1 : ℕ)), z c.divNat.divNat ⟨i, by have := i.isLt; omega⟩ *
      z c.divNat.modNat ⟨i + (c.modNat + 1 : ℕ), by have := i.isLt; omega⟩

end Domains.Biology.ComputationalBiology.AutoCrossCovariance
