/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.HittingSetDefs
public import MathlibExt.Combinatorics.SetFamily.SunflowerLemma

@[expose] public section

namespace WantedExt.TheoryOfComputation.DHittingSetKernel

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.HittingSet

/-- **Sunflower kernel for d-Hitting Set.** For every fixed positive integer `d`, there is a
polynomial-time kernelization of finite Hitting Set instances whose sets have size at most `d`,
with at most `d! * k^d * d` sets and at most `d! * k^d * d^2` universe elements.

An instance `(n, F, k)` uses the universe `{0, ..., n - 1}` and the positive-parameter convention
`0 < k ≤ n` of `WellFormed`. Each set is a list without repeated elements; collection entries
are counted with multiplicity, and empty sets are allowed. The output is well formed, has width
at most `d`, and has a positive parameter `k' ≤ k`; it has a hitting set of size at most `k'`
exactly when the input has one of size at most `k`. Input and output use the canonical product
and list bitstring encodings with Mathlib's binary natural-number encoding. The entire encoded
output has length bounded by a polynomial in `k`, chosen together with the algorithm for each
fixed `d`, so retained labels and the output parameter are included in the kernel size.

Source: M. Cygan et al., *Parameterized Algorithms*, Springer, 2015, Section 2.6,
Theorem 2.26, https://doi.org/10.1007/978-3-319-21275-3. -/
public theorem_wanted d_hitting_set_has_polynomial_kernel (d : ℕ) (hd : 0 < d) :
    ∃ (K : HittingSetInstance → HittingSetInstance) (q : Polynomial ℕ),
      IsPolyTime K ∧
      ∀ (I : HittingSetInstance), WellFormed I →
        (∀ S ∈ I.2.1, S.length ≤ d) →
        let J := K I
        WellFormed J ∧
          (∀ S ∈ J.2.1, S.length ≤ d) ∧
          J.2.2 ≤ I.2.2 ∧
          (HittingSetFeasible I ↔ HittingSetFeasible J) ∧
          J.2.1.length ≤ d.factorial * I.2.2 ^ d * d ∧
          J.1 ≤ d.factorial * I.2.2 ^ d * d ^ 2 ∧
          (bitEncode J).length ≤ q.eval I.2.2

end WantedExt.TheoryOfComputation.DHittingSetKernel
