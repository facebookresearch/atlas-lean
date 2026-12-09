/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIR
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Domains.Biology.Epidemiology.SinglePeakSIR

/-!
# Single-peak dynamics of SIR epidemics with state-dependent contact rates

The threshold dichotomy of Alutto, Como and Fagnani for feedback SIR solutions is proved in
`Domains.Biology.Epidemiology.SinglePeakSIR`.
-/
