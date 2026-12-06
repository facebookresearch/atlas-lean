/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Networking.Aimd
public import Mathlib.Topology.ContinuousOn

namespace Cslib.Algorithms.Networking.Aimd

/-- For `n > 0` and a nonnegative, nonzero allocation, Jain's fairness index lies in
`[1 / n, 1]`. It equals `1` exactly when all shares are equal, and `1 / n` exactly when
one user has a positive share. Positive scaling preserves the index, which is continuous
on the nonnegative, nonzero domain with its product topology. If a nonempty set of users
receives a common positive share and all others receive zero, the index is `s.card / n`.

Source: D.-M. Chiu and R. Jain, "Analysis of the increase and decrease algorithms for
congestion avoidance in computer networks", *Computer Networks and ISDN Systems*
17(1):1–14 (1989), Section 1.4, properties (a)–(d). -/
public theorem_wanted fairness_bounds {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hne : x ≠ 0) :
    (1 / (n : ℝ) ≤ fairness x ∧ fairness x ≤ 1) ∧
    (fairness x = 1 ↔ ∀ i j, x i = x j) ∧
    (fairness x = 1 / (n : ℝ) ↔ ∃! i, 0 < x i) ∧
    (∀ (c : ℝ) (hc : 0 < c), fairness (fun i => c * x i) = fairness x) ∧
    ContinuousOn (fairness (n := n))
      {y : Fin n → ℝ | (∀ i, 0 ≤ y i) ∧ y ≠ 0} ∧
    (∀ (s : Finset (Fin n)) (a : ℝ) (hs : s.Nonempty) (ha : 0 < a)
      (hequal : ∀ i ∈ s, x i = a) (hzero : ∀ i ∉ s, x i = 0),
      fairness x = (s.card : ℝ) / (n : ℝ))

end Cslib.Algorithms.Networking.Aimd
