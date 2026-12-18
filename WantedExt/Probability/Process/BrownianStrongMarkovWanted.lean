/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Process.Stopping
public import MathlibExt.Probability.BrownianHittingTime
public import MathlibExt.Probability.Process.BrownianStrongMarkov
public import MathlibExt.Probability.Process.BrownianStrongMarkovMapISupEqMapAbs

/-!
# The strong Markov property of Brownian motion

This module re-exports the strong Markov property, the reflection principle, the law of the
running maximum, and the one-sided hitting-time law for real Brownian motion.

## References

* J.-F. Le Gall, *Intégration, Probabilités et Processus Aléatoires* (ENS lecture notes),
  Théorème 14.5.1.
* J.-F. Le Gall, *Brownian Motion, Martingales, and Stochastic Calculus*, Graduate Texts in
  Mathematics 274, Springer, 2016, Chapter 2,
  section "The strong Markov property of Brownian motion".
-/
