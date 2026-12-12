/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import MathlibExt.Dynamics.FiniteKuramotoModelShared

@[expose] public section

namespace WantedExt.Dynamics.FiniteKuramotoSync

open WantedExt.Dynamics.FiniteKuramotoModel

noncomputable def freqSpread (N : ℕ) (omega : Fin N → ℝ) : ℝ :=
  ⨆ i, ⨆ j, |omega i - omega j|

def cohesiveArc (N : ℕ) (γ : ℝ) : Set (Fin N → ℝ) :=
  {θ | ∀ i j, |θ i - θ j| ≤ γ}

def IsKuramotoSolution (N : ℕ) (omega : Fin N → ℝ) (K : ℝ) (θ : ℝ → Fin N → ℝ) : Prop :=
  ∀ t, HasDerivAt θ (kuramotoField N omega K (θ t)) t

def IsPhaseLocked (N : ℕ) (omega : Fin N → ℝ) (K Ω : ℝ) (φ : Fin N → ℝ) : Prop :=
  ∀ i, kuramotoField N omega K φ i = Ω

/-- **Phase cohesiveness and exponential frequency synchronization for all-to-all finite-`N`
Kuramoto oscillators.** For `N ≥ 2` oscillators with natural frequencies `ω`, coupling `K`
and `γ ∈ (0, π/2)`, let `D(ω) = max_{i,j} |ω i - ω j|` (`freqSpread`) and let `Δ(γ)` be the
phase-cohesive arc of phases with all pairwise real differences `|θ i - θ j| ≤ γ`
(`cohesiveArc`). If `K > D(ω) / sin γ`, then `Δ(γ)` is positively invariant (every
`kuramotoField` solution starting in `Δ(γ)` stays in `Δ(γ)` for `t ≥ 0`), and every such
solution converges exponentially to a phase-locked state: there are a common frequency `Ω`
and offsets `φ` with `kuramotoField N ω K φ i = Ω` for all `i` (`IsPhaseLocked`), and
`C ≥ 0`, `λ > 0` with `|θ t i - Ω * t - φ i| ≤ C * exp (-λ t)` for all `t ≥ 0` and `i`
(real distance in the co-rotating frame). The bound `N ≥ 2` is the sources' standard
non-degeneracy (at least two oscillators).

Sources: N. Chopra and M. W. Spong, "On exponential synchronization of Kuramoto
oscillators", IEEE Transactions on Automatic Control 54 (2009), no. 2, 353–357,
https://doi.org/10.1109/TAC.2008.2007884; F. Dörfler and F. Bullo, "On the critical coupling
for Kuramoto oscillators", SIAM Journal on Applied Dynamical Systems 10 (2011), no. 3,
1070–1099, Theorem 4.1, https://doi.org/10.1137/10081530X; S.-Y. Ha, T. Ha, and J.-H. Kim,
"On the complete synchronization of the Kuramoto phase model", Physica D 239 (2010), no. 17,
1692–1700, https://doi.org/10.1016/j.physd.2010.05.003. -/
public theorem_wanted kuramotoField_cohesive_exp_sync (N : ℕ) (hN : 2 ≤ N)
    (omega : Fin N → ℝ) (K : ℝ) (γ : ℝ) (hγ : 0 < γ ∧ γ < Real.pi / 2)
    (hcoupling : freqSpread N omega / Real.sin γ < K) :
    (∀ θ : ℝ → Fin N → ℝ, IsKuramotoSolution N omega K θ → θ 0 ∈ cohesiveArc N γ →
      ∀ t : ℝ, 0 ≤ t → θ t ∈ cohesiveArc N γ) ∧
    (∀ θ : ℝ → Fin N → ℝ, IsKuramotoSolution N omega K θ → θ 0 ∈ cohesiveArc N γ →
      ∃ Ω : ℝ, ∃ φ : Fin N → ℝ, IsPhaseLocked N omega K Ω φ ∧
        ∃ C lam : ℝ, 0 ≤ C ∧ 0 < lam ∧
          ∀ t : ℝ, 0 ≤ t → ∀ i,
            |θ t i - Ω * t - φ i| ≤ C * Real.exp (-lam * t))

end WantedExt.Dynamics.FiniteKuramotoSync
