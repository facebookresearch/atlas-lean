/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Security.QuantitativeInformationFlow.FiniteChannel

@[expose] public section

namespace Cslib.Security.QuantitativeInformationFlow

open scoped BigOperators

/-- **Information-theoretic channels.** On finite alphabets with nonempty secret inputs,
`FiniteChannel X Y` represents a rectangular real channel matrix with entries in `[0, 1]`
and rows summing to `1`; conversely every such matrix defines a channel. Normalization
forces the observable alphabet to be nonempty. The matrix entries are the probabilities
of the corresponding row PMFs. A channel is deterministic exactly when all entries are
`0` or `1`, equivalently when each input has a unique output of nonzero probability.

A prior is a `PMF X`, and the uniform prior gives each input mass `1 / Fintype.card X`.
The prior and channel induce a joint PMF with cell mass equal to prior mass times the
channel entry. This is the unique joint law with that input marginal and those conditional
probabilities at inputs of positive prior mass; no conditional equation is imposed at
zero prior mass. Two channels cascade by multiplying the first matrix by the second.
The intermediate alphabet is nonempty because it is the second channel's input alphabet.

Source: M. S. Alvim, K. Chatzikokolakis, C. Palamidessi and G. Smith,
"Measuring information leakage using generalized gain functions", Proceedings of the
25th IEEE Computer Security Foundations Symposium (CSF 2012), Section II and Theorem 6.1. -/
theorem_wanted informationTheoreticChannels {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] (C : FiniteChannel X Y) :
    (∀ x y, C.matrix x y ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x, ∑ y, C.matrix x y = 1) ∧
    (∀ (M : Matrix X Y ℝ) (hn : ∀ x y, 0 ≤ M x y)
      (hs : ∀ x, ∑ y, M x y = 1), (FiniteChannel.ofMatrix M hn hs).matrix = M) ∧
    Nonempty Y ∧
    (∀ x y, (C.toPMF x y).toReal = C.matrix x y) ∧
    (C.IsDeterministic ↔ ∀ x y, C.matrix x y = 0 ∨ C.matrix x y = 1) ∧
    (C.IsDeterministic ↔ ∀ x, ∃! y, C.matrix x y ≠ 0) ∧
    (∀ x, (PMF.uniformFintype X x).toReal = 1 / (Fintype.card X : ℝ)) ∧
    (∀ (π : PMF X) (x : X) (y : Y),
      (C.joint π (x, y)).toReal = (π x).toReal * C.matrix x y) ∧
    (∀ π : PMF X, (C.joint π).map Prod.fst = π) ∧
    (∀ (π : PMF X) (q : PMF (X × Y)),
      q = C.joint π ↔ q.map Prod.fst = π ∧
        ∀ x, 0 < (π x).toReal → ∀ y,
          (q (x, y)).toReal / (π x).toReal = C.matrix x y) ∧
    (∀ (Z : Type*) [Fintype Z] [Nonempty Y] (D : FiniteChannel Y Z),
      (C.cascade D).matrix = C.matrix * D.matrix)

end Cslib.Security.QuantitativeInformationFlow

end
