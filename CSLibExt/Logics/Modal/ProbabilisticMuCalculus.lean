/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Order.FixedPoints
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Denotational semantics of the probabilistic modal μ-calculus

A labelled transition relates a state to a discrete probability distribution. Modalities
range over those distributions; their values at a distribution are expectations, not
Boolean tests on its support. Fixed points live in the pointwise lattice of truth degrees.

Source: M. Mio, *On the Equivalence of Game and Denotational Semantics for the Probabilistic
μ-Calculus*, Logical Methods in Computer Science 8(2:7), 2012, Definitions 2.1, 2.2 and 3.4.
-/
