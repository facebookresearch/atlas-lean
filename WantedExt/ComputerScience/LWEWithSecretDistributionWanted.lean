/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.Assumptions.LWE
public import CSLibExt.Crypto.PublicKey.Lattice.CenteredBinomial
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Distributions.Gaussian.Real
public import CSLibExt.ComputerScience.LWEWithSecretDistribution

/-!
# LWE with a prescribed secret distribution

This module re-exports the prescribed-secret LWE model, its games and their advantages from
`CSLibExt.ComputerScience.LWEWithSecretDistribution`.
-/
