/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Algebra.LinearRecurrence
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace WantedExt.Biology.IdentityByDescentWanted

/-- Identity by descent in the symmetric nearest-neighbour stepping-stone model on `ℤ`,
ignoring two events affecting the two sampled individuals in one generation. Let `N ≥ 1`
be an integer, let `0 < μ ≤ 1` and `0 < ν ≤ 1` be the mutation and migration probabilities,
and let `φ : ℤ → ℝ` be bounded and even. For every nonzero displacement `x`, suppose
`φ(x) = ν φ(x−1) + (1−2μ−2ν) φ(x) + ν φ(x+1)`. At zero suppose
`(2μ+2ν+1/(2N)) φ(0) − 2ν φ(1) = 1/(2N)`.
Let `λ₂` be the smaller root of `λ² − (2+2μ/ν)λ + 1 = 0`. Then for every integer
displacement `x`, `φ(x) = λ₂^|x| / (1+4Nμ+4Nν(1−λ₂))`, with nonnegative exponent `|x|`.

Source: R. Durrett, *Probability Models for DNA Sequence Evolution*, second edition,
Springer, New York (2008), Chapter 5, Section 5.1, Theorem 5.1 and equations (5.1)–(5.6),
pp. 162–163, https://doi.org/10.1007/978-0-387-78168-6. -/
public theorem_wanted identityByDescent_eq (N : ℤ) (μ ν : ℝ) (φ : ℤ → ℝ)
    (hN : 1 ≤ N) (hμ_pos : 0 < μ) (hμ_le_one : μ ≤ 1)
    (hν_pos : 0 < ν) (hν_le_one : ν ≤ 1)
    (hbounded : Bornology.IsBounded (Set.range φ))
    (hsymm : ∀ x : ℤ, φ (-x) = φ x)
    (hstep : ∀ x : ℤ, x ≠ 0 →
      φ x = ν * φ (x - 1) + (1 - 2 * μ - 2 * ν) * φ x + ν * φ (x + 1))
    (horigin : (2 * μ + 2 * ν + 1 / (2 * (N : ℝ))) * φ 0 - 2 * ν * φ 1 =
      1 / (2 * (N : ℝ))) :
    let lambda₂ : ℝ := (2 + 2 * μ / ν - Real.sqrt (8 * μ / ν + 4 * μ ^ 2 / ν ^ 2)) / 2
    ∀ x : ℤ, φ x = lambda₂ ^ x.natAbs /
      (1 + 4 * (N : ℝ) * μ + 4 * (N : ℝ) * ν * (1 - lambda₂))

end WantedExt.Biology.IdentityByDescentWanted
