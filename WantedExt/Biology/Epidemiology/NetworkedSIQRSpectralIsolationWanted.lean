/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NetworkedSIQRSpectralIsolation
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Order.Bounds.Defs

/-!
# Perron-weighted decay of networked SIQR epidemics under spectral isolation constraints

The networked SIQR model with isolation controls, its infected-subsystem matrix `M(σ, q | β)`
and the structural properties of that matrix are in
`Domains.Biology.Epidemiology.NetworkedSIQRSpectralIsolation`. The statement below is the decay
guarantee that holds when, on each sampling interval of a model predictive controller, the
spectral abscissa of `M` is kept at or below `-α`: the Perron-weighted norm contracts at rate
`α` inside each interval, and the `ℓ¹` norm of the infected state decays at rate `α` up to a
constant that collects one Perron-vector mismatch per sampling instant.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.NetworkedSIQRSpectralIsolationWanted

open Matrix
open scoped Matrix

open Domains.Biology.Epidemiology.NetworkedSIQRSpectralIsolation

/-- **Perron-weighted decay of a networked SIQR epidemic under per-interval spectral
constraints** (Talaei, Olshevsky, White and Paschalidis, Proposition 1). Let `ι` be a finite
nonempty set of regions, let `A` be an irreducible infection-flow matrix (its entries are
nonnegative and every region reaches every region along a path of positive length through
positive entries, that is, the directed graph of `A` is strongly connected), let `ε > 0` be the
symptom-onset rate, `ra, rs, rq > 0` the recovery rates, `βa t, βs t > 0` the transmission rates
and `qa t i, qs t i ∈ [0, B]` the isolation rates, and let `(s, xa, xs, k)` solve the networked
SIQR model on `[0, ∞)`. Write `y(t) = (xa(t), xs(t))` on `ι ⊕ ι` for the infected state and
`M(σ, q | β) = infectedMatrix A ε ra rs (βa …) (βs …) (qa …) (qs …) σ` for the
infected-subsystem matrix; `λ_max(M)`, the spectral abscissa of `M`, is the largest real part of
a complex eigenvalue of `M`, so "`λ_max(M) ≤ -α`" is written here as "every complex eigenvalue
`μ` of `M` has `Re μ ≤ -α`", and `‖y‖₁ = ∑_p |y_p|`.

Let the sampling instants be `ts m` with a constant step `ts (m + 1) = ts m + Δt`, `Δt > 0` and
`0 ≤ ts 0`, let the horizon `T > ts 0` satisfy `ts Mtot ≤ T < ts (Mtot + 1)`, and assume:

* the control and the transmission rates are constant on each sampling interval
  `[ts m, ts (m + 1))` for `m ≤ Mtot` (the source's Assumption 1);
* every susceptible proportion `s t i` is positive on `[ts 0, T]` (the source's Assumption 2),
  and the infected proportions are nonnegative at `ts 0`;
* `α > 0` and, writing `M_m = M(s (ts m), q (ts m) | β (ts m))`, every complex eigenvalue `μ` of
  `M_m` has `Re μ ≤ -α` for `m ≤ Mtot`.

Then there are vectors `v m` on `ι ⊕ ι` and reals `vbar`, `vlow` such that, for every
`m ≤ Mtot`, `v m` has positive entries, `‖v m‖₁ = ∑_p (v m)_p = 1` and `v m` is a left
eigenvector of `M_m` for an eigenvalue `r` that no complex eigenvalue of `M_m` exceeds in real
part (so `v m` is the left Perron eigenvector of `M_m` and `r = λ_max(M_m)`); `vbar` is the
greatest and `vlow` the least of the numbers `(v m)_p` for `m ≤ Mtot` and `p ∈ ι ⊕ ι`; the
Perron-weighted norm contracts on each sampling interval,

`v m ⬝ y(t) ≤ e^{-α (t - ts m)} (v m ⬝ y(ts m))` for `m ≤ Mtot` and `t ∈ [ts m, ts (m + 1))`;

and `‖y(t)‖₁ ≤ C_T e^{-α (t - ts 0)} ‖y(ts 0)‖₁` for every `t ∈ [ts 0, T]`, with
`C_T = (vbar / vlow) ^ (Mtot + 1)`.

Source: M. Talaei, A. Olshevsky, L. F. White and I. Ch. Paschalidis, "Network Epidemic Control
via Model Predictive Control", IEEE Control Systems Letters 10 (2026), 1597–1602; extended
version arXiv:2604.13357, Section II-B, Assumptions 1 and 2 and Proposition 1, Eqs. (3) and (4).
This declaration states Proposition 1 alone; the source's further results, the positive
invariance of its terminal set and its model predictive control guarantees (Theorems 1, 2
and 3), are separate statements that it does not make. The source's standing conditions
`ra, rs, rq > 0` on the recovery rates, `qa t i, qs t i ∈ [0, B]` on the isolation rates,
`T > ts 0` on the horizon, `α > 0` on the decay rate and `Δt > 0` on the sampling step are
kept as the hypotheses `_hra`, `_hrs`, `_hrq`, `_hqa`, `_hqs`, `_ht₀T`, `_hα` and `_hΔt`,
named with a leading underscore because the conclusion holds without them; `Δt > 0` even
follows from `hts`, `hMtot` and `hMtot'`. -/
theorem_wanted exists_perron_weighted_decay {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} {ε ra rs rq B α Δt T : ℝ} {Mtot : ℕ} {ts : ℕ → ℝ} {βa βs : ℝ → ℝ}
    {qa qs s xa xs k : ℝ → ι → ℝ} (hA : A.IsIrreducible) (hε : 0 < ε) (_hra : 0 < ra)
    (_hrs : 0 < rs) (_hrq : 0 < rq) (hβa : ∀ t, 0 < βa t) (hβs : ∀ t, 0 < βs t)
    (_hqa : ∀ t i, qa t i ∈ Set.Icc 0 B) (_hqs : ∀ t i, qs t i ∈ Set.Icc 0 B)
    (hsol : IsSolution A ε ra rs rq βa βs qa qs s xa xs k)
    (_hΔt : 0 < Δt) (hts : ∀ m, ts (m + 1) = ts m + Δt) (ht₀ : 0 ≤ ts 0) (_ht₀T : ts 0 < T)
    (hMtot : ts Mtot ≤ T) (hMtot' : T < ts (Mtot + 1))
    (hconst : ∀ m ≤ Mtot, ∀ t ∈ Set.Ico (ts m) (ts (m + 1)),
      βa t = βa (ts m) ∧ βs t = βs (ts m) ∧ qa t = qa (ts m) ∧ qs t = qs (ts m))
    (hs : ∀ t ∈ Set.Icc (ts 0) T, ∀ i, 0 < s t i)
    (hxa : ∀ i, 0 ≤ xa (ts 0) i) (hxs : ∀ i, 0 ≤ xs (ts 0) i) (_hα : 0 < α)
    (hspec : ∀ m ≤ Mtot, ∀ μ ∈ spectrum ℂ ((infectedMatrix A ε ra rs (βa (ts m)) (βs (ts m))
      (qa (ts m)) (qs (ts m)) (s (ts m))).map (algebraMap ℝ ℂ)), μ.re ≤ -α) :
    ∃ (v : ℕ → ι ⊕ ι → ℝ) (vbar vlow : ℝ),
      (∀ m ≤ Mtot, (∀ p, 0 < v m p) ∧ ∑ p, v m p = 1 ∧
        ∃ r : ℝ, v m ᵥ* infectedMatrix A ε ra rs (βa (ts m)) (βs (ts m)) (qa (ts m))
            (qs (ts m)) (s (ts m)) = r • v m ∧
          ∀ μ ∈ spectrum ℂ ((infectedMatrix A ε ra rs (βa (ts m)) (βs (ts m)) (qa (ts m))
            (qs (ts m)) (s (ts m))).map (algebraMap ℝ ℂ)), μ.re ≤ r) ∧
      IsGreatest {c : ℝ | ∃ m ≤ Mtot, ∃ p, v m p = c} vbar ∧
      IsLeast {c : ℝ | ∃ m ≤ Mtot, ∃ p, v m p = c} vlow ∧
      (∀ m ≤ Mtot, ∀ t ∈ Set.Ico (ts m) (ts (m + 1)),
        v m ⬝ᵥ Sum.elim (xa t) (xs t) ≤
          Real.exp (-(α * (t - ts m))) * (v m ⬝ᵥ Sum.elim (xa (ts m)) (xs (ts m)))) ∧
      ∀ t ∈ Set.Icc (ts 0) T, ∑ p, |Sum.elim (xa t) (xs t) p| ≤
        (vbar / vlow) ^ (Mtot + 1) *
          (Real.exp (-(α * (t - ts 0))) * ∑ p, |Sum.elim (xa (ts 0)) (xs (ts 0)) p|)

end WantedExt.Biology.Epidemiology.NetworkedSIQRSpectralIsolationWanted
