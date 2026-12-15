/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.CSP.SmoothedSoS

/-! # Uniformity thresholds and attainment of the SoS optimum -/

namespace Cslib.Complexity.BooleanCSP

open BooleanCube

/-- For a predicate other than constant true, a degree of uniformity exists.

Source: [V. Guruswami, P. K. Kothari and P. Manohar, *Algorithms and Certificates for Boolean
CSP Refutation* (discussion before Example 1.3, arXiv version p. 4)][guruswami2022smoothed]. -/
public theorem_wanted exists_degreeOfUniformity {k : ℕ} (P : BoolCube k → Bool)
    (hP : ∃ x, P x = false) : ∃ t, IsDegreeOfUniformity P t

/-- The degree of uniformity of the `k`-SAT predicate is `k`.

Source: [V. Guruswami, P. K. Kothari and P. Manohar, *Algorithms and Certificates for Boolean
CSP Refutation* (Example 1.3, arXiv version p. 4)][guruswami2022smoothed]. -/
public theorem_wanted sat_degreeOfUniformity (k : ℕ) :
    IsDegreeOfUniformity (satPredicate (k := k)) k

/-- The canonical objective has an attained maximum over its feasible pseudo-expectations.

Source: [V. Guruswami, P. K. Kothari and P. Manohar, *Algorithms and Certificates for Boolean
CSP Refutation* (§3.3, Fact 3.4, arXiv version p. 19)][guruswami2022smoothed]. -/
public theorem_wanted exists_canonicalSoSValue {n k m d : ℕ} (I : Instance n k m)
    (P : BoolCube k → Bool) (hm : 0 < m) (hd : Even d) (hkd : k ≤ d) :
    ∃ β, IsCanonicalSoSValue I P d β

end Cslib.Complexity.BooleanCSP
