/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.DelayInstability
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# In-phase histories in a finite delayed Kuramoto network

For `N ≥ 2` oscillators with a common real natural frequency, positive gain, binary directed
coupling without self-edges and fixed nonnegative edge-specific delays, the state is the full
continuous history on `[-max τ, 0]`. A common affine phase on that history and at all future
times solves the phase equation precisely when its slope satisfies every incoming-row equation.
The slope then lies within one gain of the natural frequency. Equality of all incoming delay
multisets suffices for existence, not uniqueness. This does not assert that phases synchronize.

Source: S. H. Park and J. Lefebvre, *Synchronization and resilience in the Kuramoto white
matter network model with adaptive state-dependent delays* (2020), Eqs. (1), (4)–(6), (15)
and Appendix A, https://doi.org/10.1186/s13408-020-00091-y. Only fixed baseline delays and
identical phase offsets are considered here.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.DelayedKuramoto

open Set MathlibExt.Analysis.ODE.DelayInstability
open scoped NNReal

/-- A network of `N ≥ 2` oscillators with common natural angular frequency, positive gain,
directed binary incoming edges without loops, and a fixed nonnegative lag per ordered pair.
Only incoming edges enter the interaction; phase is in radians and lags are in time units. -/
structure Network (N : ℕ) where
  two_le : 2 ≤ N
  naturalFrequency : ℝ
  gain : ℝ
  gain_pos : 0 < gain
  incoming : Fin N → Finset (Fin N)
  no_self : ∀ i, i ∉ incoming i
  lag : Fin N → Fin N → ℝ≥0

namespace Network

variable {N : ℕ} (G : Network N)

/-- Assume `N ≥ 2` oscillators with common real natural frequency, positive gain, loopless
directed binary coupling and fixed nonnegative edge-specific lags. The history radius is the
maximum of the ordered-pair lags. -/
noncomputable def radius : ℝ≥0 :=
  Finset.univ.sup fun p : Fin N × Fin N => G.lag p.1 p.2

/-- Assume `N ≥ 2` oscillators with common real natural frequency, positive gain, loopless
directed binary coupling and fixed nonnegative edge-specific lags. The presynaptic sample from
`j` to `i` is at minus that pair’s lag in the common history interval. -/
noncomputable def lagPoint (i j : Fin N) : Icc (-(G.radius : ℝ)) 0 :=
  ⟨-(G.lag i j : ℝ), neg_le_neg (show G.lag i j ≤ G.radius from
    Finset.le_sup (b := (i, j)) (f := fun p : Fin N × Fin N => G.lag p.1 p.2) (by simp)),
    neg_nonpos.mpr (G.lag i j).coe_nonneg⟩

/-- Assume `N ≥ 2` oscillators with common real natural frequency, positive gain, loopless
directed binary coupling and fixed nonnegative edge-specific lags. A history is a continuous
path of all coordinates on the closed interval from minus the maximum lag to zero. -/
abbrev History (𝕜 : Type*) [TopologicalSpace 𝕜] := C(Icc (-(G.radius : ℝ)) 0, Fin N → 𝕜)

/-- Assume `N ≥ 2` oscillators with common real natural frequency, positive gain, loopless
directed binary coupling and fixed nonnegative edge-specific lags. Subtract coordinate `i` now
from coordinate `j` at its own lag to `i`; this gives a continuous linear functional on real
or complex histories. -/
noncomputable def edgeDiff (𝕜 : Type*) [RCLike 𝕜] (i j : Fin N) : G.History 𝕜 →L[𝕜] 𝕜 :=
  (ContinuousLinearMap.proj j : (Fin N → 𝕜) →L[𝕜] 𝕜).comp
    (ContinuousMap.evalCLM (R := 𝕜) (G.lagPoint i j)) -
    (ContinuousLinearMap.proj i : (Fin N → 𝕜) →L[𝕜] 𝕜).comp (ContinuousMap.evalCLM (R := 𝕜)
      (⟨0, neg_nonpos.mpr G.radius.coe_nonneg, le_rfl⟩ : Icc (-(G.radius : ℝ)) 0))

/-- Assume `N ≥ 2` oscillators with common real natural frequency, positive gain, loopless
directed binary coupling and fixed nonnegative edge-specific lags. Restrict a full history to
the interval of the lag from `j` to `i`. Its delayed sample is the point-delay operator at
that specific endpoint (identity delayed coefficient, zero present coefficient). -/
theorem edgeDiff_eq_pointDelay (𝕜 : Type*) [RCLike 𝕜] (i j : Fin N) (ψ : G.History 𝕜) :
    G.edgeDiff 𝕜 i j ψ =
      pointDelay (G.lag i j).coe_nonneg 0 (ContinuousLinearMap.id 𝕜 (Fin N → 𝕜))
        (ψ.comp ⟨fun s : Icc (-(G.lag i j : ℝ)) 0 =>
          ⟨s.1, (G.lagPoint i j).property.1.trans s.property.1, s.property.2⟩, by fun_prop⟩) j -
        ψ ⟨0, neg_nonpos.mpr G.radius.coe_nonneg, le_rfl⟩ i := by
  simp [pointDelay_apply, edgeDiff, lagPoint]

/-- Assume `N ≥ 2` oscillators with common real natural frequency, positive gain, loopless
directed binary coupling and fixed nonnegative edge-specific lags. The phase velocity adds to
the natural frequency the sum of the sines of incoming delayed phase differences, scaled by
gain divided by `N`, not by in-degree. -/
noncomputable def field (ψ : G.History ℝ) (i : Fin N) : ℝ :=
  G.naturalFrequency + G.gain / N * ∑ j ∈ G.incoming i, Real.sin (G.edgeDiff ℝ i j ψ)

/-- The in-phase path with slope `Ω` and common offset `b` on the entire real line, including
all negative history times, for `N` real phases. -/
def inPhase (N : ℕ) (Ω b : ℝ) : C(ℝ, Fin N → ℝ) := ⟨fun t _ => Ω * t + b, by fun_prop⟩

/-- Assume `N ≥ 2` oscillators with common real natural frequency, positive gain, loopless
directed binary coupling and fixed nonnegative edge-specific lags. The incoming row’s phase
velocity on a common affine history of slope `Ω` depends on each active lag through its own
sine term. -/
noncomputable def rowFrequency (Ω : ℝ) (i : Fin N) : ℝ :=
  G.naturalFrequency + G.gain / N * ∑ j ∈ G.incoming i, Real.sin (-(Ω * G.lag i j))

private theorem edgeDiff_segment (Ω b t : ℝ) (i j : Fin N) :
    G.edgeDiff ℝ i j (segment G.radius (inPhase N Ω b) t) = -(Ω * G.lag i j) := by
  change Ω * (t + -↑(G.lag i j)) + b - (Ω * (t + 0) + b) = _
  ring

private theorem deriv_inPhase (Ω b t : ℝ) :
    HasDerivAt (inPhase N Ω b) (fun _ => Ω) t := by
  apply hasDerivAt_pi.mpr
  intro i
  simpa [inPhase] using (((hasDerivAt_id t).const_mul Ω).add_const b)

/-- For `N ≥ 2` oscillators with one natural frequency, positive gain, loopless directed binary
coupling and fixed nonnegative ordered-pair lags, the common affine path (with its matching
full history) solves the nonlinear equation exactly when its slope satisfies every row. -/
theorem isSolution_inPhase_iff (Ω b : ℝ) :
    IsSolution G.radius G.field (inPhase N Ω b) ↔ ∀ i, Ω = G.rowFrequency Ω i := by
  constructor
  · intro h i
    simpa [field, rowFrequency, edgeDiff_segment] using
      congrFun ((deriv_inPhase Ω b 0).unique (h 0 le_rfl)) i
  · intro h t _
    convert deriv_inPhase Ω b t using 1
    funext i
    simpa [field, rowFrequency, edgeDiff_segment] using (h i).symm

/-- For a finite loopless directed binary network of `N ≥ 2` oscillators with common natural
frequency, positive gain and fixed nonnegative edge lags, even one row's frequency map lies
within one gain of the natural frequency, whether or not the input slope solves the equation. -/
theorem rowFrequency_mem (Ω : ℝ) (i : Fin N) :
    G.rowFrequency Ω i ∈ Icc (G.naturalFrequency - G.gain) (G.naturalFrequency + G.gain) := by
  have hnNat : 0 < N := by have := G.two_le; omega
  have hn : (0 : ℝ) < N := by exact_mod_cast hnNat
  have hc : ((G.incoming i).card : ℝ) ≤ N := by
    exact_mod_cast ((G.incoming i).card_le_univ.trans_eq (Fintype.card_fin N))
  have hu := Finset.sum_le_sum fun (j : Fin N) (_ : j ∈ G.incoming i) =>
    Real.sin_le_one (-(Ω * G.lag i j))
  have hl := Finset.sum_le_sum fun (j : Fin N) (_ : j ∈ G.incoming i) =>
    Real.neg_one_le_sin (-(Ω * G.lag i j))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg] at hu hl
  have hg := div_nonneg G.gain_pos.le hn.le
  have he : G.gain / N * N = G.gain := div_mul_cancel₀ _ hn.ne'
  unfold rowFrequency
  constructor
  · have := mul_le_mul_of_nonneg_left (show -(N : ℝ) ≤ _ from (neg_le_neg hc).trans hl) hg
    linarith
  · have := mul_le_mul_of_nonneg_left (hu.trans hc) hg
    linarith

/-- In a finite loopless directed binary network with `N ≥ 2`, common natural frequency,
positive gain and fixed nonnegative edge lags, the slope of any common affine solution with
its matching initial history lies between the natural frequency minus and plus the gain. -/
theorem frequency_mem_of_solution {Ω b : ℝ} (h : IsSolution G.radius G.field (inPhase N Ω b)) :
    Ω ∈ Icc (G.naturalFrequency - G.gain) (G.naturalFrequency + G.gain) := by
  let i : Fin N := ⟨0, by have := G.two_le; omega⟩
  exact ((G.isSolution_inPhase_iff Ω b).mp h i) ▸ G.rowFrequency_mem Ω i

/-- Assume `N ≥ 2` oscillators with common real natural frequency, positive gain, loopless
directed binary coupling and fixed nonnegative edge-specific lags. Collect the incoming delays
at oscillator `i` with multiplicity; missing edges contribute nothing. -/
noncomputable def lagProfile (i : Fin N) : Multiset ℝ≥0 := (G.incoming i).val.map (G.lag i)

private theorem row_eq_of_profile {i k : Fin N} (h : G.lagProfile i = G.lagProfile k) (Ω : ℝ) :
    G.rowFrequency Ω i = G.rowFrequency Ω k := by
  apply congrArg (fun s : ℝ => G.naturalFrequency + G.gain / N * s)
  simpa only [lagProfile, Finset.sum, Multiset.map_map, Function.comp_def] using
    congrArg (fun s : Multiset ℝ≥0 => (s.map fun τ : ℝ≥0 => Real.sin (-(Ω * (τ : ℝ)))).sum) h

/-- For a finite directed binary network without loops, `N ≥ 2`, one natural frequency and
positive gain, if all rows have the same multiset of incoming fixed nonnegative delays,
some slope within one gain of the natural frequency solves the equation with any common
phase offset and its matching affine history. The slope need not be unique. -/
theorem exists_inPhase_of_lagProfile (h : ∀ i k, G.lagProfile i = G.lagProfile k) :
    ∃ Ω ∈ Icc (G.naturalFrequency - G.gain) (G.naturalFrequency + G.gain),
      ∀ b, IsSolution G.radius G.field (inPhase N Ω b) := by
  let k : Fin N := ⟨0, by have := G.two_le; omega⟩
  have hc : Continuous (fun Ω => G.rowFrequency Ω k) :=
    continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun j _ =>
      Real.continuous_sin.comp (continuous_id.mul continuous_const).neg))
  obtain ⟨Ω, hΩ, he⟩ := exists_mem_Icc_isFixedPt_of_mapsTo hc.continuousOn
    (show G.naturalFrequency - G.gain ≤ G.naturalFrequency + G.gain by linarith [G.gain_pos])
    (fun x _ => G.rowFrequency_mem x k)
  have fixed : G.rowFrequency Ω k = Ω := he
  exact ⟨Ω, hΩ, fun b => (G.isSolution_inPhase_iff Ω b).mpr fun i =>
    fixed.symm.trans (G.row_eq_of_profile (h k i) Ω)⟩

/-- Assume `N ≥ 2` oscillators with common real natural frequency, positive gain, loopless
directed binary coupling and fixed nonnegative edge-specific lags. At common affine slope `Ω`,
weight each delayed-minus-present history difference by its own cosine and by gain divided by
`N`. The same real coefficients act on real and complex histories. -/
noncomputable def linearField (𝕜 : Type*) [RCLike 𝕜] (Ω : ℝ) :
    G.History 𝕜 →L[𝕜] (Fin N → 𝕜) :=
  ContinuousLinearMap.pi fun i => (G.gain / N) •
    ∑ j ∈ G.incoming i, Real.cos (Ω * G.lag i j) • G.edgeDiff 𝕜 i j

/-- For `N ≥ 2` oscillators with common natural frequency, positive gain, directed binary
coupling without loops and fixed nonnegative lags, the nonlinear sine field has the displayed
Fréchet derivative on the full real history space at every segment of the common affine path.
This is a first-order statement, not an exact equation for finite perturbations. -/
theorem hasFDerivAt_field_segment (Ω b t : ℝ) : HasFDerivAt G.field (G.linearField ℝ Ω)
    (segment G.radius (inPhase N Ω b) t) := by
  apply hasFDerivAt_pi.mpr
  intro i
  apply HasFDerivAt.const_add
  apply HasFDerivAt.fun_const_smul (c := G.gain / N)
  apply HasFDerivAt.fun_sum
  intro j _
  simpa only [edgeDiff_segment, Real.cos_neg] using
    ((G.edgeDiff ℝ i j).hasFDerivAt (x := segment G.radius (inPhase N Ω b) t)).sin

end Network

end Domains.Biology.Neuroscience.DelayedKuramoto
