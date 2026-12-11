/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.StationaryPath
public import WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted

/-!
# Feynman–Kac formula for the generating function of chord currents

For a Schnakenberg network on a finite state space, the continuous-time Markov chain with jump
rates `W(ω → ω')` is the chain of `ProbabilityTheory.ctmcPathMeasure` for the rate matrix with
these off-diagonal entries. The chord current `G_l(t)` of a path counts its jumps `a_l → b_l`
minus its jumps `b_l → a_l` in `[0, t]`, where a jump `a → b` at a time `s > 0` means that the
path equals `a` on some interval `(s - ε, s)` and equals `b` at `s`. The wanted statement is the
Feynman–Kac representation of `E_ν[exp(-λ · G(t))]` through the tilted generator `L_λ`.

Source: D. Andrieux and P. Gaspard, "Fluctuation theorem for currents and Schnakenberg network
theory", Journal of Statistical Physics 127 (2007) 107–131, arXiv:cond-mat/0512254v3, Section
III, equations (40)–(46).
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The **rate matrix** of the jump process of a Schnakenberg network: `W(ω → ω')` off the
diagonal and `-∑_{ω'' ≠ ω} W(ω → ω'')` on it. -/
noncomputable def SchnakenbergNetwork.rateMatrix (M : SchnakenbergNetwork Ω ι) :
    Matrix Ω Ω ℝ :=
  fun ω ω' => if ω = ω' then -∑ ω'' ∈ Finset.univ.erase ω, M.W ω ω'' else M.W ω ω'

/-- With nonnegative rates, `SchnakenbergNetwork.rateMatrix` is a rate matrix. -/
theorem SchnakenbergNetwork.isRateMatrix_rateMatrix (M : SchnakenbergNetwork Ω ι)
    (hW : ∀ ω ω', 0 ≤ M.W ω ω') : IsRateMatrix M.rateMatrix where
  nonneg_of_ne ω ω' h := by simpa [rateMatrix, h] using hW ω ω'
  sum_row ω := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω)]
    have h : ∑ ω' ∈ Finset.univ.erase ω, M.rateMatrix ω ω' =
        ∑ ω' ∈ Finset.univ.erase ω, M.W ω ω' :=
      Finset.sum_congr rfl fun ω' hω' => by
        simp [rateMatrix, (Finset.ne_of_mem_erase hω').symm]
    rw [h]
    simp [rateMatrix]

/-- The **times of the jumps `a → b`** of a path `x` in `(0, t]`: the times `s` with
`0 < s ≤ t` such that `x u = a` for all `u < s` close enough to `s`, and `x s = b`. -/
def jumpTimes (a b : Ω) (t : ℝ≥0) (x : ℝ≥0 → Ω) : Set ℝ≥0 :=
  {s | s ∈ Set.Ioc 0 t ∧ (∀ᶠ u in 𝓝[<] s, x u = a) ∧ x s = b}

/-- The **chord current** `G_l(t)` of a path `x`: the number of its jumps `a_l → b_l` minus the
number of its jumps `b_l → a_l` in `[0, t]`, where `(a_l, b_l)` is the oriented chord `l`. A set
of jump times is counted by `Set.ncard`, which is `0` for an infinite set. -/
noncomputable def SchnakenbergNetwork.chordCurrent (M : SchnakenbergNetwork Ω ι) (l : ι)
    (t : ℝ≥0) (x : ℝ≥0 → Ω) : ℝ :=
  ((jumpTimes (M.chord l).1 (M.chord l).2 t x).ncard : ℝ) -
    (jumpTimes (M.chord l).2 (M.chord l).1 t x).ncard

variable [Fintype ι]

/-- **Feynman–Kac formula for the generating function of chord currents.** Let `M` be a valid
Schnakenberg network on a finite state space `Ω` (rates `W(ω → ω')`, a spanning tree with oriented
chords `l`, the orientation numbers `s_l(ω, ω')` and the tilted generator `L_λ`), let `ν` be a
probability law on `Ω`, and let `(X_t)_{t ≥ 0}` be the continuous-time Markov chain with jump rates
`W(ω → ω')` started from `ν`, with path law `ctmcPathMeasure` for `M.rateMatrix`. Let `G_l(t)` be
the number of jumps `a_l → b_l` minus the number of jumps `b_l → a_l` of `X` in `[0, t]`. Then for
every real `λ = (λ_l)_l` and every `t ≥ 0`,
`E_ν[exp(-λ · G(t))] = ∑_{ω₀, ω'} ν(ω₀) (exp(t L_λ))(ω', ω₀)`.

Source: Andrieux and Gaspard (2007), arXiv:cond-mat/0512254v3, Section III, equations (40)–(46).
The source derives the identity for the stationary initial law (its equation (46)), through the
expectations `F_t(ω)` from each fixed initial state `ω` (its equations (40)–(45)); it does not
state it for an arbitrary initial law `ν`. -/
public theorem_wanted SchnakenbergNetwork.integral_exp_chordCurrent [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (M : SchnakenbergNetwork Ω ι) (hM : M.Valid) (ν : Ω → ℝ)
    (hν : ∀ ω, 0 ≤ ν ω) (hν₁ : ∑ ω, ν ω = 1) (lam : ι → ℝ) (t : ℝ≥0) :
    ∫ x, Real.exp (-∑ l, lam l * M.chordCurrent l t x)
        ∂ctmcPathMeasure (M.isRateMatrix_rateMatrix hM.nonneg) ν =
      ∑ ω₀, ∑ ω', ν ω₀ * NormedSpace.exp ((t : ℝ) • M.tilted lam) ω' ω₀

end WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted
