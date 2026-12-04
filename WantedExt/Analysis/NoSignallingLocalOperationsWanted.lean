/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.LinearAlgebra.Matrix.PartialTrace
public import PhyslibExt.QuantumInfo.Channels

/-! # No-signalling for local operations -/

namespace WantedExt.Analysis.NoSignallingLocalOperationsWanted

open MathlibExt.LinearAlgebra.Matrix.PartialTrace

/-- **No-signalling for local operations.** Let `ρ` be a state on `X ⊗ Y` and let `Ψ` be a
quantum channel from `Y` to any output system `Y'`. Then the reduced state on `X` is unchanged:
`Tr_{Y'}((id_X ⊗ Ψ)(ρ)) = Tr_Y(ρ)`, with the partial traces over the second factor
(`partialTraceRight`) applied to the underlying density matrices. The invariant is the
unconditioned marginal; the state of `X` conditioned on a particular measurement outcome on `Y`
can differ. Channels are completely positive and trace-preserving maps (`CPTPMap`).

Sources: J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
Section 2.1.3, equation (2.33) and Definition 2.13
(https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf); R. de Wolf, *Quantum Computing: Lecture Notes*,
arXiv:1907.09415v6, Chapter 18, Exercise 7 (https://arxiv.org/pdf/1907.09415v6). -/
public theorem_wanted noSignalling_localOperations {dX dY dY' : Type*}
    [Fintype dX] [Fintype dY] [Fintype dY']
    [DecidableEq dX] [DecidableEq dY] [DecidableEq dY']
    (ρ : MState (dX × dY)) (Ψ : CPTPMap dY dY') :
    partialTraceRight ((((CPTPMap.id : CPTPMap dX dX) ⊗ᶜᵖ Ψ) ρ).m)
      = partialTraceRight ρ.m

end WantedExt.Analysis.NoSignallingLocalOperationsWanted
