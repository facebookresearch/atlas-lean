/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The Crooks entropy-production fluctuation theorem

Crooks (1999) considers a system with stochastic, Markovian dynamics driven by a time-dependent
protocol and coupled to a heat bath at inverse temperature `β`. Here the dynamics run in discrete
time on a finite state space `σ`: a path is `x = (x_0, …, x_n)`, the forward process starts from
the density `ρ_F` and uses the transition matrices `M_0, …, M_{n-1}` of the forward protocol,
and the reverse process starts from `ρ_R` and uses the matrices `M^R_0, …, M^R_{n-1}` of the
time-reversed protocol. The time reversal of a path is `x̄(-t)`, `(x̄_n, …, x̄_0)`, where
`x ↦ x̄` is an involution of `σ` (reversing momenta). The heat absorbed from the bath is a
functional of the path and of the protocol: `Q_F[x]` under the forward protocol and `Q_R[y]`
under the time-reversed protocol, odd under time reversal in the sense
`Q_R[x̄(-t)] = -Q_F[x]`. The dynamics are **microscopically reversible** (Eq. (5)):

  `P[x | λ] = e^{-β Q_F[x]} P[x̄(-t) | λ̄]`,

relating the conditional path probabilities of the two protocols. For arbitrary positive initial
densities `ρ_F`, `ρ_R`, as here, the statements use the path functionals
`ω_F[x] = ln ρ_F(x_0) - ln ρ_R(x̄_n) - β Q_F[x]` of the forward process and
`ω_R[y] = ln ρ_R(y_0) - ln ρ_F(ȳ_n) - β Q_R[y]` of the reverse process. By microscopic
reversibility, `ω_F[x]` agrees with the log-ratio `ln (P_F[x] / P_R[x̄(-t)])` of the path
probabilities where these are positive (they vanish together), and extends it to the paths of
probability zero in both directions, where the ratio is undefined: transitions need only be
nonnegative, and with identity transitions every path that changes state is such a path.
`ω_F` is Crooks's entropy production (Eq. (6)) when the initial density of the reverse process
is the time reversal of the final density of the forward process. The fluctuation theorem
(Eq. (2)) is `P_F(+ω) = e^{ω} P_R(-ω)` for the distributions of `ω_F` and `ω_R`.
When both processes start in equilibrium (`ρ_F ∝ e^{-β E_0}`, `ρ_R(x̄) ∝ e^{-β E_1(x)}`),
`ω_F = β (W - ΔF)` with the work `W = E_1(x_n) - E_0(x_0) - Q_F[x]` (Eq. (10)), and summing the
theorem gives the nonequilibrium work relation `⟨e^{-β W}⟩ = e^{-β ΔF}` (Eq. (3)). Canonical
initial densities do not make the final forward density that of `E_1` (identity transitions keep
`ρ_F`), so `β (W - ΔF)` is the entropy production of Eq. (6) only when the forward process ends
in the equilibrium of `E_1`, as in the source, where the system relaxes to it after the driving;
the work relation holds without this.
The continuous-time version and the steady-state case of the source are not stated.

This module proves that the path weights of a process with an initial probability vector and
stochastic transition matrices sum to `1` (`sum_pathProb`), and the work relation
(`work_relation`): for each path `x`, `P_F[x] e^{-β W[x]} = (Z_1 / Z_0) P_R[x̄(-t)]` by
microscopic reversibility, and summing over the paths, which time reversal permutes, gives
`Z_1 / Z_0 = e^{-β ΔF}`. The fluctuation theorem itself is the request
`WantedExt.Biology.Biophysics.CrooksFluctuationTheoremWanted.fluctuation_theorem`.

Sources: G. E. Crooks, "Entropy production fluctuation theorem and the nonequilibrium work
relation for free energy differences", Phys. Rev. E 60 (1999) 2721–2726, Eqs. (2), (3), (5), (6)
and (10) (arXiv:cond-mat/9901352).
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.CrooksFluctuationTheoremWanted

open Finset

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ}

/-- A path of `n` steps: the states `x_0, …, x_n`. -/
abbrev Path (σ : Type*) (n : ℕ) : Type _ := Fin (n + 1) → σ

/-- The time reversal `x̄(-t)` of a path: `(x̄_n, …, x̄_0)` for the involution `bar` of states. -/
def reversePath (bar : σ → σ) (x : Path σ n) : Path σ n :=
  fun j => bar (x (Fin.rev j))

/-- The path weight `∏_i M_i(x_i, x_{i+1})` of the path `x` under the matrices `M_0, …, M_{n-1}`
of a protocol, for arbitrary real entries. When every `M_i` is stochastic (nonnegative entries,
each row summing to `1`), it is the conditional probability of following `x` from `x_0`. -/
def condPathProb (M : Fin n → σ → σ → ℝ) (x : Path σ n) : ℝ :=
  ∏ i : Fin n, M i (x i.castSucc) (x i.succ)

/-- The path weight `ρ(x_0) ∏_i M_i(x_i, x_{i+1})` of the path `x` for the initial weights `ρ`
and the matrices `M`, for arbitrary real entries. When `ρ` is a probability vector and every `M_i`
is stochastic, it is the probability of `x` for the process with initial law `ρ` and transition
matrices `M`. -/
def pathProb (ρ : σ → ℝ) (M : Fin n → σ → σ → ℝ) (x : Path σ n) : ℝ :=
  ρ (x 0) * condPathProb M x

/-- The path functional `ω[x] = ln ρ(x_0) - ln ρ'(x̄_n) - β Q[x]` of a path of the process with
initial density `ρ` and heat functional `Q` (that of its own protocol), where `ρ'` is the initial
density of the other process; `ρ` and `ρ'` are arbitrary positive laws. Under microscopic
reversibility (`MicroReversible`), it agrees with the log-ratio `ln (P[x] / P'[x̄(-t)])` of the
probability of `x` under this process and that of its time reversal under the other on their
common positive support (the two probabilities vanish together), and extends it to the paths
where both vanish and the ratio is undefined: transitions need only be nonnegative, and with
identity transitions every path that changes state is such a path. It is Crooks's entropy
production (Eq. (6)) when `ρ'` is the time reversal of the final density of this process. -/
noncomputable def entropyProduction (bar : σ → σ) (ρ ρ' : σ → ℝ) (β : ℝ) (Q : Path σ n → ℝ)
    (x : Path σ n) : ℝ :=
  Real.log (ρ (x 0)) - Real.log (ρ' (bar (x (Fin.last n)))) - β * Q x

/-- The setting of Crooks (1999): `bar` is an involution of the states; the initial densities
`ρ_F` and `ρ_R` are positive probability vectors; the transition matrices `M` (forward
protocol) and `MR` (time-reversed protocol) are stochastic; the heats `QF` (forward protocol)
and `QR` (time-reversed protocol) satisfy `QR[x̄(-t)] = -QF[x]` for every path `x`; and the
dynamics are microscopically reversible:
`∏_i M_i(x_i, x_{i+1}) = e^{-β QF[x]} ∏_i MR_i(x̄_{n-i}, x̄_{n-i-1})` for every path `x`. -/
structure MicroReversible (bar : σ → σ) (β : ℝ) (ρF ρR : σ → ℝ) (M MR : Fin n → σ → σ → ℝ)
    (QF QR : Path σ n → ℝ) : Prop where
  bar_bar : ∀ s, bar (bar s) = s
  ρF_pos : ∀ s, 0 < ρF s
  ρR_pos : ∀ s, 0 < ρR s
  sum_ρF : ∑ s, ρF s = 1
  sum_ρR : ∑ s, ρR s = 1
  M_nonneg : ∀ i s s', 0 ≤ M i s s'
  MR_nonneg : ∀ i s s', 0 ≤ MR i s s'
  sum_M : ∀ i s, ∑ s', M i s s' = 1
  sum_MR : ∀ i s, ∑ s', MR i s s' = 1
  heat_reverse : ∀ x, QR (reversePath bar x) = -QF x
  micro_rev : ∀ x,
    condPathProb M x = Real.exp (-β * QF x) * condPathProb MR (reversePath bar x)


omit [DecidableEq σ] in
/-- Under an initial probability vector and stochastic matrices, the path weights sum to `1`. -/
theorem sum_pathProb {ρ : σ → ℝ} (hρ : ∑ s, ρ s = 1) :
    ∀ {n : ℕ} (M : Fin n → σ → σ → ℝ), (∀ i s, ∑ s', M i s s' = 1) →
      ∑ x : Path σ n, pathProb ρ M x = 1
  | 0, M, _ => by
    rw [← hρ]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) σ) _ _ (fun x => by
      simp [pathProb, condPathProb, Equiv.funUnique])
  | n + 1, M, hM => by
    have ih := sum_pathProb hρ (fun i : Fin n => M i.castSucc) (fun i s => hM _ s)
    rw [← (Fin.snocEquiv fun _ => σ).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    rw [← ih]
    refine Finset.sum_congr rfl fun p _ => ?_
    have key : ∀ s, pathProb ρ M ((Fin.snocEquiv fun _ => σ) (s, p)) =
        pathProb ρ (fun i : Fin n => M i.castSucc) p * M (Fin.last n) (p (Fin.last n)) s := by
      intro s
      have h0 : (Fin.snoc p s : Path σ (n + 1)) 0 = p 0 := Fin.snoc_castSucc (α := fun _ => σ) s p 0
      simp only [Fin.snocEquiv, Equiv.coe_fn_mk, pathProb, condPathProb, Fin.prod_univ_castSucc, h0,
        Fin.snoc_castSucc, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_last]
      ring
    simp only [key, ← Finset.mul_sum, hM, mul_one]

omit [DecidableEq σ] in
/-- **Nonequilibrium work relation.** Assume the setting `MicroReversible` with `β > 0` and
canonical initial densities: `ρ_F(s) = e^{-β E_0(s)} / Z_0` and
`ρ_R(bar s) = e^{-β E_1(s)} / Z_1` for all `s`, with `Z_0 = ∑_s e^{-β E_0(s)}` and
`Z_1 = ∑_s e^{-β E_1(s)}`. Let the work be `W[x] = E_1(x_n) - E_0(x_0) - QF[x]` and
`ΔF = -β⁻¹ ln Z_1 + β⁻¹ ln Z_0`. Then the forward path functional
`ω_F[x] = ln ρ_F(x_0) - ln ρ_R(x̄_n) - β QF[x]` (`entropyProduction` with the forward heat `QF`,
which agrees with the forward path log-ratio where that is defined) is `β (W[x] - ΔF)` for every
path (Crooks 1999, Eq. (10)), and `∑_x P_F[x] e^{-β W[x]} = e^{-β ΔF}` (Eq. (3)). Canonical
initial densities do not make the final density of the forward process that of `E_1` (identity
transitions keep `ρ_F`), so `ω_F` is the entropy production of Eq. (6) only when the forward
process ends in the equilibrium of `E_1`, as in the source, where the system relaxes to it after
the driving; the work relation holds without this.

Source: G. E. Crooks, "Entropy production fluctuation theorem and the nonequilibrium work
relation for free energy differences", Phys. Rev. E 60 (1999) 2721–2726, Eqs. (10) and (3)
(arXiv:cond-mat/9901352). -/
theorem work_relation (bar : σ → σ) (β : ℝ) (hβ : 0 < β) (ρF ρR : σ → ℝ)
    (M MR : Fin n → σ → σ → ℝ) (QF QR : Path σ n → ℝ)
    (h : MicroReversible bar β ρF ρR M MR QF QR) (E₀ E₁ : σ → ℝ)
    (hρF : ∀ s, ρF s = Real.exp (-β * E₀ s) / ∑ s', Real.exp (-β * E₀ s'))
    (hρR : ∀ s, ρR (bar s) = Real.exp (-β * E₁ s) / ∑ s', Real.exp (-β * E₁ s')) :
    (∀ x : Path σ n, entropyProduction bar ρF ρR β QF x =
      β * ((E₁ (x (Fin.last n)) - E₀ (x 0) - QF x) -
        (-β⁻¹ * Real.log (∑ s', Real.exp (-β * E₁ s')) +
          β⁻¹ * Real.log (∑ s', Real.exp (-β * E₀ s'))))) ∧
      ∑ x : Path σ n, pathProb ρF M x * Real.exp (-β * (E₁ (x (Fin.last n)) - E₀ (x 0) - QF x)) =
        Real.exp (-β * (-β⁻¹ * Real.log (∑ s', Real.exp (-β * E₁ s')) +
          β⁻¹ * Real.log (∑ s', Real.exp (-β * E₀ s')))) := by
  have hβ0 : β ≠ 0 := hβ.ne'
  have hne : (Finset.univ : Finset σ).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    have := h.sum_ρF
    rw [hc, Finset.sum_empty] at this
    exact zero_ne_one this
  set Z₀ := ∑ s', Real.exp (-β * E₀ s') with hZ₀
  set Z₁ := ∑ s', Real.exp (-β * E₁ s') with hZ₁
  have hZ₀pos : 0 < Z₀ := Finset.sum_pos (fun s _ => Real.exp_pos _) hne
  have hZ₁pos : 0 < Z₁ := Finset.sum_pos (fun s _ => Real.exp_pos _) hne
  have hrev : Function.Involutive (reversePath (n := n) bar) := by
    intro x
    funext j
    simp [reversePath, h.bar_bar]
  have hpath : ∀ x : Path σ n, pathProb ρF M x *
      Real.exp (-β * (E₁ (x (Fin.last n)) - E₀ (x 0) - QF x)) =
      Z₁ / Z₀ * pathProb ρR MR (reversePath bar x) := by
    intro x
    have hlast : reversePath bar x 0 = bar (x (Fin.last n)) := by
      simp [reversePath]
    rw [pathProb, pathProb, h.micro_rev x, hρF, hlast, hρR]
    rw [show -β * (E₁ (x (Fin.last n)) - E₀ (x 0) - QF x) =
      -β * E₁ (x (Fin.last n)) + -(-β * E₀ (x 0)) + -(-β * QF x) by ring]
    rw [Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
    field_simp
  refine ⟨fun x => ?_, ?_⟩
  · rw [entropyProduction, hρF, hρR, Real.log_div (Real.exp_pos _).ne' hZ₀pos.ne',
      Real.log_div (Real.exp_pos _).ne' hZ₁pos.ne', Real.log_exp, Real.log_exp]
    field_simp
    ring
  · rw [Finset.sum_congr rfl fun x _ => hpath x, ← Finset.mul_sum,
      Fintype.sum_equiv hrev.toPerm (fun x => pathProb ρR MR (reversePath bar x))
        (fun y => pathProb ρR MR y) (fun x => rfl),
      sum_pathProb h.sum_ρR MR h.sum_MR, mul_one]
    rw [show -β * (-β⁻¹ * Real.log Z₁ + β⁻¹ * Real.log Z₀) = Real.log Z₁ - Real.log Z₀ by
      field_simp; ring]
    rw [Real.exp_sub, Real.exp_log hZ₁pos, Real.exp_log hZ₀pos]

end WantedExt.Biology.Biophysics.CrooksFluctuationTheoremWanted
