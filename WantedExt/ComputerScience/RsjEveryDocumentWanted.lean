/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.InformationRetrieval.BinaryIndependence

namespace Cslib.InformationRetrieval

/-- For `N ≥ 1` documents, a term occurring in every document (`df = N`) has
half-smoothed Robertson–Spärck Jones weight `-log (2N + 1)`, which is strictly negative.

Source: S. Robertson and H. Zaragoza, *The probabilistic relevance framework: BM25 and
beyond*, Foundations and Trends in Information Retrieval 3(4) (2009), Section 3.1,
Equation (3.3), p. 349 (the weight without relevance information). -/
public theorem_wanted rsj_self_eq_neg_log_and_neg (N : ℕ) (hN : 1 ≤ N) :
    rsj N N = -Real.log (2 * (N : ℝ) + 1) ∧ rsj N N < 0

end Cslib.InformationRetrieval
