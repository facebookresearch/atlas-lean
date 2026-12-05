/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
public import MathlibExt.Analysis.Control.DiscreteReachabilityMatrix

/-!
# Single-input structural controllability with nodal time constants

The effective state matrix of the nodal model is `A - Matrix.diagonal p`.
Structural controllability chooses the available parameters while preserving
all a-priori-zero entries. One scalar input may drive every node.
-/

@[expose] public section

namespace WantedExt.Biology.SingleInputStructuralControllabilityWanted

open MathlibExt.Analysis.Control

/-- The nodal network admits a controllable parameter realization with the fixed input
matrix `B`. Zeros of `A` and `p` are structural zeros, so they must remain zero in `A'`
and `p'`; other entries are independent free real parameters, allowed to vanish.
The existing `reachabilityMatrix` at horizon `N` is precisely the Kalman matrix
`[B, (A' - diag(p')) B, …, (A' - diag(p'))^(N-1) B]`. -/
def HasControllableRealization {N P : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (p : Fin N → ℝ) (B : Matrix (Fin N) (Fin P) ℝ) : Prop :=
  ∃ (A' : Matrix (Fin N) (Fin N) ℝ) (p' : Fin N → ℝ),
    (∀ i k, A i k = 0 → A' i k = 0) ∧
    (∀ i, p i = 0 → p' i = 0) ∧
    (reachabilityMatrix (A' - Matrix.diagonal p') B N).rank = N

/-- **One input suffices** (Cowan et al., Proposition 1). For any finite nonempty directed
network, if each node has an available nonzero intrinsic-dynamics parameter or a self-link,
then a controllable realization exists with the single all-ones input column. The least
number of independent inputs for which some input matrix admits a controllable realization
is therefore one.

`A` and `p` specify which parameters are available, rather than fixing their values in the
realization. In particular, cancellation between a self-link and an intrinsic pole does not
remove the available diagonal parameter. No positivity assumption on `p` is required.
The hypothesis `0 < N` makes explicit the nonempty-network condition: a system with no states
needs no inputs.

Source: N. J. Cowan, E. J. Chastain, D. A. Vilhena, J. S. Freudenberg, C. T. Bergstrom,
"Nodal dynamics, not degree distributions, determine the structural controllability of complex
networks", PLoS ONE 7(6) (2012), e38398, Equations (1)–(4) and Proposition 1,
https://doi.org/10.1371/journal.pone.0038398. -/
theorem_wanted singleInput_structuralControllability {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → ℝ)
    (hnodal : ∀ i, p i ≠ 0 ∨ A i i ≠ 0) :
    HasControllableRealization A p (fun _ (_ : Fin 1) => 1) ∧
      IsLeast {P : ℕ | ∃ B : Matrix (Fin N) (Fin P) ℝ,
        HasControllableRealization A p B} 1

end WantedExt.Biology.SingleInputStructuralControllabilityWanted
