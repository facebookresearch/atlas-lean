/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.KrullDimension.Basic

@[expose] public noncomputable section

namespace WantedExt.RingTheory.PolynomialRingKrullDim

/-- **A polynomial ring in `n` variables over a field has dimension `n`.**
For a field `K`, `ringKrullDim (MvPolynomial (Fin n) K) = n`, and every maximal
chain `p 0 < ... < p m` of prime ideals has length `m = n`, where a chain is maximal
when no prime ideal can be added to it to form a longer chain.

Source: Gathmann, Commutative Algebra, Chapter 11, Proposition 11.9 (with Remark 11.4);
Altman and Kleiman, A Term of Commutative Algebra, Theorem (15.13), p. 92. -/
public theorem_wanted polynomialRingKrullDim (K : Type*) [Field K] (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) K) = n ∧
      ∀ (m : ℕ) (p : Fin (m + 1) → Ideal (MvPolynomial (Fin n) K)),
        (∀ i, (p i).IsPrime) →
          StrictMono p →
            (¬ ∃ q : Ideal (MvPolynomial (Fin n) K),
              q.IsPrime ∧ (∀ i, q ≠ p i) ∧ ∀ i, q ≤ p i ∨ p i ≤ q) →
            m = n

end WantedExt.RingTheory.PolynomialRingKrullDim
