/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingChainTransferMatrix

/-!
# Zero-field susceptibility of the Ising chain

## i. Overview

The magnetic response and integrated spin correlations of the existing periodic Ising chain.

## ii. References

* Michael E. Peskin, *Solution of the 1-Dimensional Ising Model*, Physics 212, equations
  (32)–(36), page 5, https://www.slac.stanford.edu/~mpeskin/Physics212/Ising1d.pdf.
* James H. Taylor, *Susceptibility of the one-dimensional Ising model: is the singularity at
  T = 0 an essential one?*, arXiv:2001.01693v1, equation (16), page 5,
  https://arxiv.org/pdf/2001.01693v1. Only the exact finite-ring formula is used; its
  size-dependent low-temperature regime is distinct from a fixed-temperature volume limit.

## iii. Implementation

### A. Thermodynamic magnetic response

Use the magnetization and Gibbs correlations already proved by Atlas's transfer-matrix
solution. Magnetic moments are one and susceptibility is per spin. The inverse temperature
is held fixed when the number of sites tends to infinity.

### B. Finite-ring integrated correlations

The ring convention includes the self-bond at one site and the doubled bond at two sites.

## iv. Background

This extends the contributors' existing `IsingChainTransferMatrix` formalization; it uses
its actual Gibbs averages and thermodynamic magnetization. No VOA or scaling-limit
identification is required.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace StatMech.IsingChain

open WantedExt.Analysis.IsingChainTransferMatrixWanted

/-- **Thermodynamic zero-field susceptibility per spin.** The field derivative of the
existing infinite-chain magnetization, with inverse temperature `β` and coupling `J`. -/
noncomputable def zeroFieldSusceptibility (J β : ℝ) : ℝ :=
  deriv (magnetization J β) 0

/-- **Finite-ring integrated zero-field correlations per spin.** The sum over all separations
from a fixed site, multiplied by `β`, for a ring of `N` sites. -/
noncomputable def ringCorrelationSusceptibility (N : ℕ) [NeZero N] (J β : ℝ) : ℝ :=
  β * ∑ r ∈ Finset.range N, gibbsAvg N J β 0
    (fun σ => StatMech.Ising.spin σ 0 * StatMech.Ising.spin σ (r : ZMod N))

end StatMech.IsingChain
