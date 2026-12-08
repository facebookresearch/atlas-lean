/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.ControlTheory.Hybrid.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import MathlibExt.Analysis.HybridExecutionGluing

/-!
# Gluing the flow segments of a hybrid execution

The flow segments of a hybrid trajectory over a finite hybrid time set glue
into a single continuous trajectory satisfying an integral equation driven
by the active vector field. The time set and the segments are those of
`ControlTheory.Hybrid.Trajectory`.

This module re-exports the theorem from `MathlibExt.Analysis.HybridExecutionGluing`.
-/
