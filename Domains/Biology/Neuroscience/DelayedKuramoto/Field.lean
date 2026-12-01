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

With common natural frequency, positive gain, binary directed coupling and fixed nonnegative
edge-specific lags, the full history determines each row's phase velocity. A common affine phase
with matching initial history solves the equation exactly when every row gives its slope. For
`N > 0`, this slope lies within one gain of the natural frequency, and equal multisets of active
incoming lags suffice for existence, not uniqueness. These results allow self-edges and a single
oscillator. The physical specialization considered here is the loopless network with `N ≥ 2`;
no claim of synchronization from arbitrary histories or of an empty physical network is made.

Source: S. H. Park and J. Lefebvre, *Synchronization and resilience in the Kuramoto white
matter network model with adaptive state-dependent delays* (2020), Eqs. (1), (4)–(6), (15)
and Appendix A, https://doi.org/10.1186/s13408-020-00091-y. Only fixed baseline delays and
identical phase offsets are considered here.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.DelayedKuramoto

open Set MathlibExt.Analysis.ODE.DelayInstability
open scoped NNReal

/-- Finite phase-network data: a common real natural angular frequency, positive gain, binary
directed incoming sets and fixed nonnegative ordered-pair lags. A self-edge is allowed. The
fixed-delay, loopless model with `N ≥ 2` is a specialization; frequency and time units are
consistent with phases measured in radians. -/
structure Network (N : ℕ) where
  naturalFrequency : ℝ
  gain : ℝ
  gain_pos : 0 < gain
  incoming : Fin N → Finset (Fin N)
  lag : Fin N → Fin N → ℝ≥0

namespace Network

variable {N : ℕ} (G : Network N)

/-- The finite supremum of all fixed nonnegative ordered-pair delays, including those of absent
edges. This is the maximum if there is at least one oscillator and zero for an empty index
set. -/
noncomputable def radius : ℝ≥0 :=
  Finset.univ.sup fun p : Fin N × Fin N => G.lag p.1 p.2

/-- For indices `i,j` of a finite network with fixed nonnegative lags, `−τᵢⱼ` is in the history
interval from minus the supremum of the ordered-pair lags to zero. -/
noncomputable def lagPoint (i j : Fin N) : Icc (-(G.radius : ℝ)) 0 :=
  ⟨-(G.lag i j : ℝ), neg_le_neg (show G.lag i j ≤ G.radius from
    Finset.le_sup (b := (i, j)) (f := fun p : Fin N × Fin N => G.lag p.1 p.2) (by simp)),
    neg_nonpos.mpr (G.lag i j).coe_nonneg⟩

/-- For finite network data with fixed nonnegative ordered-pair delays, histories are continuous
maps from the closed interval `[-radius,0]` to all oscillator coordinates. The radius is the
finite supremum of those delays. -/
abbrev History (𝕜 : Type*) [TopologicalSpace 𝕜] := C(Icc (-(G.radius : ℝ)) 0, Fin N → 𝕜)

/-- For finite network data with fixed nonnegative delays and indices `i,j`, the continuous
linear functional on real or complex histories returns `ψⱼ(−τᵢⱼ) − ψᵢ(0)`. The two
evaluations can differ even for `j = i`. -/
noncomputable def edgeDiff (𝕜 : Type*) [RCLike 𝕜] (i j : Fin N) : G.History 𝕜 →L[𝕜] 𝕜 :=
  (ContinuousLinearMap.proj j : (Fin N → 𝕜) →L[𝕜] 𝕜).comp
    (ContinuousMap.evalCLM (R := 𝕜) (G.lagPoint i j)) -
    (ContinuousLinearMap.proj i : (Fin N → 𝕜) →L[𝕜] 𝕜).comp (ContinuousMap.evalCLM (R := 𝕜)
      (⟨0, neg_nonpos.mpr G.radius.coe_nonneg, le_rfl⟩ : Icc (-(G.radius : ℝ)) 0))

/-- For finite network data with fixed nonnegative delays and indices `i,j`, restrict a real or
complex history `ψ` to `[-τᵢⱼ,0]`. With zero present coefficient and identity delayed
coefficient, `pointDelay` of this restriction samples the vector at `−τᵢⱼ`. Its `j`th
coordinate **minus** `ψᵢ(0)` is `edgeDiff`, namely `ψⱼ(−τᵢⱼ) − ψᵢ(0)`. -/
theorem edgeDiff_eq_pointDelay (𝕜 : Type*) [RCLike 𝕜] (i j : Fin N) (ψ : G.History 𝕜) :
    G.edgeDiff 𝕜 i j ψ =
      pointDelay (G.lag i j).coe_nonneg 0 (ContinuousLinearMap.id 𝕜 (Fin N → 𝕜))
        (ψ.comp ⟨fun s : Icc (-(G.lag i j : ℝ)) 0 =>
          ⟨s.1, (G.lagPoint i j).property.1.trans s.property.1, s.property.2⟩, by fun_prop⟩) j -
        ψ ⟨0, neg_nonpos.mpr G.radius.coe_nonneg, le_rfl⟩ i := by
  simp [pointDelay_apply, edgeDiff, lagPoint]

/-- For finite directed binary coupling with common real natural frequency `ω₀`, positive gain
`g` and fixed nonnegative edge lags `τᵢⱼ`, the velocity at row `i` of a full real history `ψ`
is `ω₀ + (g/N) ∑_{j ∈ incoming i} sin(ψⱼ(−τᵢⱼ) − ψᵢ(0))`. Here `N` is the number of
oscillators, not the in-degree; the row can contain a self-edge. -/
noncomputable def field (ψ : G.History ℝ) (i : Fin N) : ℝ :=
  G.naturalFrequency + G.gain / N * ∑ j ∈ G.incoming i, Real.sin (G.edgeDiff ℝ i j ψ)

/-- The in-phase path with slope `Ω` and common offset `b` on the entire real line, including
all negative history times, for `N` real phases. -/
def inPhase (N : ℕ) (Ω b : ℝ) : C(ℝ, Fin N → ℝ) := ⟨fun t _ => Ω * t + b, by fun_prop⟩

/-- For finite directed binary coupling with common real natural frequency `ω₀`, positive gain
`g` and fixed nonnegative edge lags `τᵢⱼ`, the velocity of row `i` on a common affine history
of slope `Ω` is `ω₀ + (g/N) ∑_{j ∈ incoming i} sin(−Ω τᵢⱼ)`. The sum includes an active
self-edge at its own lag. -/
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

/-- For finite directed binary coupling with common real natural frequency `ω₀`, positive gain
`g` and fixed nonnegative edge lags `τᵢⱼ`, the common affine path `Ωt+b` with its matching
full history solves the nonlinear equation exactly when `Ω` equals the row frequency for
every `i`. The equality is rowwise, including any self-input; it is not an attraction claim. -/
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

/-- For finite directed binary coupling with common real natural frequency `ω₀`, positive gain
`g` and fixed nonnegative edge lags `τᵢⱼ`, the velocity of any specified row `i : Fin N` at
any candidate slope lies in `[ω₀−g,ω₀+g]`: the row itself witnesses `N > 0`. No self-edge
exclusion or solution assumption is needed. -/
theorem rowFrequency_mem (Ω : ℝ) (i : Fin N) :
    G.rowFrequency Ω i ∈ Icc (G.naturalFrequency - G.gain) (G.naturalFrequency + G.gain) := by
  have hnNat : 0 < N := Nat.zero_lt_of_lt i.isLt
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

/-- For `N > 0` oscillators with common natural frequency `ω₀`, positive gain `g`, binary
directed coupling and fixed nonnegative edge lags, the slope of a common affine solution with
matching full history lies in `[ω₀−g,ω₀+g]`, including when the graph has self-edges. -/
theorem frequency_mem_of_solution (hN : 0 < N) {Ω b : ℝ}
    (h : IsSolution G.radius G.field (inPhase N Ω b)) :
    Ω ∈ Icc (G.naturalFrequency - G.gain) (G.naturalFrequency + G.gain) := by
  let i : Fin N := ⟨0, hN⟩
  exact ((G.isSolution_inPhase_iff Ω b).mp h i) ▸ G.rowFrequency_mem Ω i

/-- For a specified row of a finite binary directed network with fixed nonnegative delays,
collect its active incoming delays with multiplicity, including its own lag if it has a
self-edge. Absent edges contribute nothing. -/
noncomputable def lagProfile (i : Fin N) : Multiset ℝ≥0 := (G.incoming i).val.map (G.lag i)

private theorem row_eq_of_profile {i k : Fin N} (h : G.lagProfile i = G.lagProfile k) (Ω : ℝ) :
    G.rowFrequency Ω i = G.rowFrequency Ω k := by
  apply congrArg (fun s : ℝ => G.naturalFrequency + G.gain / N * s)
  simpa only [lagProfile, Finset.sum, Multiset.map_map, Function.comp_def] using
    congrArg (fun s : Multiset ℝ≥0 => (s.map fun τ : ℝ≥0 => Real.sin (-(Ω * (τ : ℝ)))).sum) h

/-- For `N > 0` oscillators with common natural frequency `ω₀`, positive gain `g`, binary
directed coupling and fixed nonnegative edge lags, suppose every row has the same multiset of
active incoming lags. Then some `Ω ∈ [ω₀−g,ω₀+g]` gives a solution `Ωt+b` for any common
offset `b` with its matching full history. This does not imply uniqueness. -/
theorem exists_inPhase_of_lagProfile (hN : 0 < N) (h : ∀ i k, G.lagProfile i = G.lagProfile k) :
    ∃ Ω ∈ Icc (G.naturalFrequency - G.gain) (G.naturalFrequency + G.gain),
      ∀ b, IsSolution G.radius G.field (inPhase N Ω b) := by
  let k : Fin N := ⟨0, hN⟩
  have hc : Continuous (fun Ω => G.rowFrequency Ω k) :=
    continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun j _ =>
      Real.continuous_sin.comp (continuous_id.mul continuous_const).neg))
  obtain ⟨Ω, hΩ, he⟩ := exists_mem_Icc_isFixedPt_of_mapsTo hc.continuousOn
    (show G.naturalFrequency - G.gain ≤ G.naturalFrequency + G.gain by linarith [G.gain_pos])
    (fun x _ => G.rowFrequency_mem x k)
  have fixed : G.rowFrequency Ω k = Ω := he
  exact ⟨Ω, hΩ, fun b => (G.isSolution_inPhase_iff Ω b).mpr fun i =>
    fixed.symm.trans (G.row_eq_of_profile (h k i) Ω)⟩

/-- For finite directed binary coupling with common real natural frequency `ω₀`, positive gain
`g` and fixed nonnegative edge lags `τᵢⱼ`, the continuous linear map at common affine slope
`Ω` has row `Lᵢ(ψ) = (g/N) ∑_{j ∈ incoming i} cos(Ω τᵢⱼ) (ψⱼ(−τᵢⱼ) − ψᵢ(0))`. The same real
coefficients act on real and complex histories; a self-input retains both time samples. -/
noncomputable def linearField (𝕜 : Type*) [RCLike 𝕜] (Ω : ℝ) :
    G.History 𝕜 →L[𝕜] (Fin N → 𝕜) :=
  ContinuousLinearMap.pi fun i => (G.gain / N) •
    ∑ j ∈ G.incoming i, Real.cos (Ω * G.lag i j) • G.edgeDiff 𝕜 i j

/-- For finite directed binary coupling with common real natural frequency `ω₀`, positive gain
`g` and fixed nonnegative edge lags `τᵢⱼ`, the Fréchet derivative of the nonlinear sine field
at any full segment of the common path `Ωt+b` is `linearField ℝ Ω`: it sends a real history
increment `ψ` to the vector with row `(g/N) ∑_{j ∈ incoming i} cos(Ω τᵢⱼ) (ψⱼ(−τᵢⱼ) −
ψᵢ(0))`. This differential is not an exact equation for finite perturbations. -/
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
