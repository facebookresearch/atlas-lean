/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MessagePosteriorDrift
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example (p : Fin 3 → Bool → ℝ) (p0 : ∀ i a, 0 ≤ p i a) (p1 : ∀ i, ∑ a, p i a = 1)
    (m : Bool → ℝ) (m0 : ∀ b, 0 ≤ m b) (q : Bool → (Fin 3 → Bool) → ℝ) (q0 : ∀ b x, 0 ≤ q b x)
    (q1 : ∀ b, 0 < m b → ∑ x, q b x = 1) (mix : ∀ x, (∑ b, m b*q b x) = ∏ i, p i (x i))
    (pos : 0 < m true) :=
  (message_posterior_drift 3 p p0 p1 m m0 q q0 q1 mix).1 true pos
