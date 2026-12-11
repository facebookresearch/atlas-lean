/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace WantedExt.Biology.Neuroscience.TimeCompressedInputs

open Filter MeasureTheory Set
open scoped Topology

/-- **Time-compressed input pulses and firing threshold.** Let $I$ be continuous and nonnegative
on $[0,\infty)$, with $I(t)\to0$ at infinity, integrable charge $q=\int_0^\infty I(t)\,dt>0$,
and let $I_\varepsilon(t)=\varepsilon^{-1}I(t/\varepsilon)$ for $\varepsilon>0$. Each compressed
pulse has charge $q$. Time constants $\tau$ are strictly positive.

The unreset leaky trajectory starts at zero and satisfies $v'=-v/\tau+I_\varepsilon$ on
$[0,\infty)$, with a right derivative at zero. It scales as
$v_\varepsilon(t,\tau)=v_1(t/\varepsilon,\tau/\varepsilon)$. Its attained maximum over
nonnegative times strictly decreases with $\varepsilon$, tending to $q$ from the right at
zero and to zero at infinity. A spike means the trajectory first reaches $1$, before any
reset. When $q>1$ this happens exactly for $0<\varepsilon\le\varepsilon_0$ for a positive
$\varepsilon_0$; when $q\le1$ it never happens. For two positive compressions that both spike,
the smaller compression uses strictly less charge up to the first hit.

The quadratic trajectory starts at zero and satisfies $v'=-v(1-v)/\tau+I_\varepsilon$ on its
maximal forward interval, with a right derivative at zero. Its right endpoint is either infinite,
or a positive real time at which the trajectory tends to $+\infty$ from the left (a spike).
Its extended-real supremum on that interval is $M_\varepsilon$, equal to $+\infty$ exactly
when it blows up. When $q>1$, some positive $\varepsilon_0$ separates $M_\varepsilon=+\infty$
for $0<\varepsilon<\varepsilon_0$, $M_{\varepsilon_0}=1$, and $M_\varepsilon<1$ for
$\varepsilon>\varepsilon_0$. When $q\le1$, $M_\varepsilon<1$ for every positive compression.

For constant drive $1/\Delta$ with $\Delta>0$, the leaky trajectory from zero solves
$v'=-v/\tau+1/\Delta$. Its first threshold hit exists exactly when $\Delta<\tau$, and then
occurs at $T_\Delta=\tau\log((\tau/\Delta)/(\tau/\Delta-1))$. The charge $T_\Delta/\Delta$
equals $\varphi(\tau/\Delta)$, where $\varphi(s)=s\log(s/(s-1))$ decreases strictly on $s>1$;
the charge therefore increases strictly with $\Delta$ on $0<\Delta<\tau$.

Source: C. Börgers, J. Li and N. Kopell, *Approximate, not perfect synchrony maximizes the
downstream effectiveness of excitatory neuronal ensembles*, J. Math. Neurosci. 4 (2014), 10,
[doi:10.1186/2190-8567-4-10](https://doi.org/10.1186/2190-8567-4-10), §§2.1–2.2
(Eqs. (1)–(2), (6)–(8), (14)–(15)), §§3.1–3.3 (Eqs. (18)–(22), Lemma 2 and Theorems 1–2),
and §§4.1–4.2 (Theorem 3 and Eq. (26)) for the leaky charge comparison. The source does
not prove that this charge comparison is strict, or that it holds when the larger compression
is $\varepsilon_0$: Theorem 3 compares latencies for $0<\varepsilon<\varepsilon_0$, and §4.2
says that the charge increases with $\varepsilon$. -/
public theorem_wanted timeCompressedInputFiringThreshold (I : ℝ → ℝ)
    (hcontinuous : ContinuousOn I (Ici 0)) (hnonneg : ∀ t ≥ 0, 0 ≤ I t)
    (hdecay : Tendsto I atTop (𝓝 0)) (hintegrable : IntegrableOn I (Ioi 0))
    (hcharge : 0 < ∫ t in Ioi 0, I t) :
    let q := ∫ t in Ioi 0, I t
    let compressed (ε t : ℝ) := ε⁻¹ * I (t / ε)
    let firstHit (v : ℝ → ℝ) (T : ℝ) :=
      0 < T ∧ v T = 1 ∧ ∀ t ∈ Ico 0 T, v t < 1
    (∀ ε : ℝ, 0 < ε → IntegrableOn (compressed ε) (Ioi 0) ∧
      (∫ t in Ioi 0, compressed ε t) = q) ∧
    (∃ v : ℝ → ℝ → ℝ → ℝ, ∃ peak : ℝ → ℝ → ℝ,
      (∀ ε τ : ℝ, 0 < ε → 0 < τ →
        v ε τ 0 = 0 ∧
        (∀ t ≥ 0, HasDerivWithinAt (v ε τ) (-(v ε τ t) / τ + compressed ε t) (Ici 0) t) ∧
        IsGreatest (v ε τ '' Ici 0) (peak ε τ) ∧
        ∀ t ≥ 0, v ε τ t = v 1 (τ / ε) (t / ε)) ∧
      ∀ τ : ℝ, 0 < τ →
        StrictAntiOn (fun ε => peak ε τ) (Ioi 0) ∧
        Tendsto (fun ε => peak ε τ) (𝓝[>] 0) (𝓝 q) ∧
        Tendsto (fun ε => peak ε τ) atTop (𝓝 0) ∧
        (1 < q → ∃ ε₀ > 0, ∀ ε > 0,
          (∃ T, firstHit (v ε τ) T) ↔ ε ≤ ε₀) ∧
        (q ≤ 1 → ∀ ε > 0, ¬ ∃ T, firstHit (v ε τ) T) ∧
        ∀ ε₁ ε₂ T₁ T₂ : ℝ, 0 < ε₁ → ε₁ < ε₂ →
          firstHit (v ε₁ τ) T₁ → firstHit (v ε₂ τ) T₂ →
          (∫ t in 0..T₁, compressed ε₁ t) < ∫ t in 0..T₂, compressed ε₂ t) ∧
    (∀ τ : ℝ, 0 < τ → ∃ v : ℝ → ℝ → ℝ, ∃ endTime : ℝ → WithTop ℝ,
      let times (ε : ℝ) : Set ℝ := {t | 0 ≤ t ∧ (t : WithTop ℝ) < endTime ε}
      let peak (ε : ℝ) : EReal := sSup ((fun t => (v ε t : EReal)) '' times ε)
      (∀ ε : ℝ, 0 < ε →
        (0 : WithTop ℝ) < endTime ε ∧ v ε 0 = 0 ∧
        (∀ t ∈ times ε,
          HasDerivWithinAt (v ε) (-(v ε t * (1 - v ε t)) / τ + compressed ε t) (times ε) t) ∧
        (∀ T : ℝ, endTime ε = (T : WithTop ℝ) → Tendsto (v ε) (𝓝[<] T) atTop) ∧
        (peak ε = ⊤ ↔ endTime ε ≠ ⊤)) ∧
      (1 < q → ∃ ε₀ > 0, peak ε₀ = 1 ∧
        (∀ ε ∈ Ioo 0 ε₀, peak ε = ⊤) ∧ ∀ ε > ε₀, peak ε < 1) ∧
      (q ≤ 1 → ∀ ε > 0, peak ε < 1)) ∧
    (let φ (s : ℝ) := s * Real.log (s / (s - 1))
     StrictAntiOn φ (Ioi 1) ∧
     ∀ τ : ℝ, 0 < τ →
       StrictMonoOn (fun Δ => φ (τ / Δ)) (Ioo 0 τ) ∧
       ∀ Δ : ℝ, 0 < Δ →
         let v (t : ℝ) := τ / Δ - (τ / Δ) * Real.exp (-t / τ)
         v 0 = 0 ∧
         (∀ t ≥ 0, HasDerivWithinAt v (-(v t) / τ + 1 / Δ) (Ici 0) t) ∧
         ((∃ T, firstHit v T) ↔ Δ < τ) ∧
         (Δ < τ →
           let T := τ * Real.log ((τ / Δ) / (τ / Δ - 1))
           firstHit v T ∧ T / Δ = φ (τ / Δ)))

end WantedExt.Biology.Neuroscience.TimeCompressedInputs
