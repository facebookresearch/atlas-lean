/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import MathlibExt.Probability.ProbabilityGeneratingFunction
public import MathlibExt.Probability.Queueing.TransformMoments

/-!
# Moments from generating functions and Laplace–Stieltjes transforms

The probability generating function is `MathlibExt.Probability.pgf`. Its values at zero
and one and its independent-sum rule are already available through `pgf_zero`, `pgf_one`,
and `pgf_add_of_indepFun`. The Laplace–Stieltjes transform is the moment-generating function
at the negated argument. Its normalization at zero is `ProbabilityTheory.mgf_zero`, and its
sum and convex-mixture rules use `IndepFun.mgf_add`, `mgf_add_measure`, and `mgf_smul_measure`.
-/
