/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.LevinsNetwork
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Domains.Biology.Epidemiology.NIMFASpectralThresholdNimfaEquations
public import Domains.Biology.Epidemiology.NIMFASpectralThresholdNimfaSpectralThreshold

/-!
# NIMFA equations and their spectral epidemic threshold

The N-intertwined mean-field approximation (NIMFA) of SIS epidemics on a graph, stated as the
network Levins model `LevinsNetwork.IsSolution (β • A) (fun _ => δ)`. The theorem
`nimfa_equations` is proved in `Domains.Biology.NIMFASpectralThresholdNimfaEquations`, and the
theorem `nimfa_spectral_threshold` is proved in
`Domains.Biology.NIMFASpectralThresholdNimfaSpectralThreshold`.
-/

@[expose] public section

namespace WantedExt.Biology.NIMFASpectralThresholdWanted

open Filter Topology Matrix MathlibExt.Biology.Ecology

end WantedExt.Biology.NIMFASpectralThresholdWanted
