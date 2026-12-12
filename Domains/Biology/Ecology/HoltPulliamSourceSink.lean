/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.Analysis.Calculus.DerivSignNearPoint
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.InvariantRegions
import MathlibExt.Analysis.ODE.LyapunovIntegral
import MathlibExt.Analysis.ODE.LyapunovStability

/-!
# The Holt–Pulliam source–sink persistence threshold

The two-patch source–sink model couples a source with logistic growth to a sink with mortality
by dispersal between them. The theorem
`WantedExt.Biology.HoltPulliamSourceSinkWanted.source_sink_persistence_threshold` states, for
$r_1 > 0$, $K_1 > 0$, $s_2 > 0$, $d_{12} > 0$ and $d_{21} \ge 0$, its persistence threshold and,
below and above it, the equilibria and the behaviour of the solutions listed under Main results.

## Main results

* `WantedExt.Biology.HoltPulliamSourceSinkWanted.source_sink_persistence_threshold`: the
  threshold $\theta = d_{12} s_2 / (s_2 + d_{21})$ is positive. If $r_1 \le \theta$, the origin
  is the only nonnegative equilibrium and every solution that starts in the nonnegative quadrant
  converges to it. If $r_1 > \theta$, there is a unique positive equilibrium $(N_1^*, N_2^*)$,
  with $N_1^* = K_1 (1 - \theta / r_1)$ and $N_2^* = d_{12} N_1^* / (s_2 + d_{21})$. When
  $d_{21} > 0$, every solution that starts in the quadrant away from the origin converges to it,
  and stays within any given distance of it if it starts close enough. When $d_{21} = 0$, every
  solution with $N_1(0) > 0$ and $N_2(0) \ge 0$ converges to it, and a solution with
  $N_1(0) = 0$ and $N_2(0) \ge 0$ stays on the axis $N_1 = 0$, where $N_2$ decays exponentially
  to $0$. If moreover $s_2 (1 + d_{12} / (s_2 + d_{21})) < r_1$, then $N_1^* + N_2^* > K_1$.

## Implementation notes

* The theorem and the definitions it uses keep the full names they had in the wanted module,
  so that the page stays linked.
* Solutions that start in the quadrant stay in it
  (`MetaMathlibExt.orthant_invariant_of_boundary_nonneg`), and they are bounded, since
  $(N_1 + N_2)' \le C - s_2 (N_1 + N_2)$ for a constant $C$.
* For $r_1 \le \theta$, $V = N_1 + d_{21} N_2 / (s_2 + d_{21})$ has $V' \le -(r_1/K_1) N_1^2$,
  so $N_1 \to 0$ (`MathlibExt.Analysis.ODE.BarrierDissipation.tendsto_zero_of_dissipation`),
  and then $N_2 \to 0$ (`tendsto_of_hasDerivAt_mul_sub`).
* For $r_1 > \theta$, let $(N_1^*, N_2^*)$ be the positive equilibrium and
  $L_a(x) = \int_a^x (1 - a/\sigma)\,d\sigma$
  (`MathlibExt.Analysis.ODE.LyapunovIntegral.lyapunovIntegral`). Along positive solutions,
  $V = L_{N_1^*}(N_1) + \frac{d_{21} N_2^*}{d_{12} N_1^*} L_{N_2^*}(N_2)$ has
  $V' \le -(r_1/K_1)(N_1 - N_1^*)^2$. This gives convergence as above and, for $d_{21} > 0$,
  stability, since $V$ is small only near the equilibrium.
* A solution that starts on the boundary of the quadrant away from the origin (with
  $N_1(0) > 0$ when $d_{21} = 0$) is positive after some time
  (`MathlibExt.Analysis.Calculus.eventually_lt_of_hasDerivAt_pos`). With $d_{21} = 0$ and
  $N_1(0) = 0$, Grönwall's inequality gives $N_1 = 0$ for all times.
-/

@[expose] public section

namespace WantedExt.Biology.HoltPulliamSourceSinkWanted

open Filter Topology

noncomputable def theta (s2 d12 d21 : ℝ) : ℝ :=
  d12 * s2 / (s2 + d21)

noncomputable def eqSource (r1 K1 s2 d12 d21 : ℝ) : ℝ :=
  K1 * (1 - d12 * s2 / (r1 * (s2 + d21)))

noncomputable def eqSink (r1 K1 s2 d12 d21 : ℝ) : ℝ :=
  d12 / (s2 + d21) * eqSource r1 K1 s2 d12 d21

structure IsSolution (r1 K1 s2 d12 d21 : ℝ) (N1 N2 : ℝ → ℝ) : Prop where
  hasDerivAt_source : ∀ t, 0 ≤ t →
    HasDerivAt N1 (r1 * N1 t * (1 - N1 t / K1) - d12 * N1 t + d21 * N2 t) t
  hasDerivAt_sink : ∀ t, 0 ≤ t →
    HasDerivAt N2 (-s2 * N2 t + d12 * N1 t - d21 * N2 t) t

def IsEquilibrium (r1 K1 s2 d12 d21 N1 N2 : ℝ) : Prop :=
  r1 * N1 * (1 - N1 / K1) - d12 * N1 + d21 * N2 = 0 ∧
    -s2 * N2 + d12 * N1 - d21 * N2 = 0

-- The theorem's docstring defines these.
attribute [nolint docBlame] theta eqSource eqSink IsSolution IsSolution.hasDerivAt_source
  IsSolution.hasDerivAt_sink IsEquilibrium

section

variable {r1 K1 s2 d12 d21 : ℝ} {N1 N2 : ℝ → ℝ}

private theorem IsSolution.shift (h : IsSolution r1 K1 s2 d12 d21 N1 N2) {t0 : ℝ}
    (ht0 : 0 ≤ t0) :
    IsSolution r1 K1 s2 d12 d21 (fun t => N1 (t0 + t)) (fun t => N2 (t0 + t)) where
  hasDerivAt_source t ht := (h.hasDerivAt_source (t0 + t) (by linarith)).comp_const_add t0 t
  hasDerivAt_sink t ht := (h.hasDerivAt_sink (t0 + t) (by linarith)).comp_const_add t0 t

private theorem IsSolution.nonneg (hd12 : 0 ≤ d12) (hd21 : 0 ≤ d21)
    (h : IsSolution r1 K1 s2 d12 d21 N1 N2) (h1 : 0 ≤ N1 0) (h2 : 0 ≤ N2 0) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ N1 t ∧ 0 ≤ N2 t := by
  let F : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y =>
    ![r1 * y 0 * (1 - y 0 / K1) - d12 * y 0 + d21 * y 1, -s2 * y 1 + d12 * y 0 - d21 * y 1]
  have hF : LocallyLipschitz F := by
    apply ContDiff.locallyLipschitz (𝕂 := ℝ)
    refine contDiff_pi.2 fun i => ?_
    fin_cases i <;> simp only [F, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> fun_prop
  have hbd : ∀ y : Fin 2 → ℝ, (∀ s, 0 ≤ y s) → ∀ i, y i = 0 → 0 ≤ F y i := by
    intro y hy i hi
    fin_cases i
    · simp only [F, Fin.zero_eta, Matrix.cons_val_zero] at hi ⊢
      rw [hi]
      simpa using mul_nonneg hd21 (hy 1)
    · simp only [F, Fin.mk_one, Matrix.cons_val_one] at hi ⊢
      rw [hi]
      simpa using mul_nonneg hd12 (hy 0)
  let x : ℝ → Fin 2 → ℝ := fun t => ![N1 t, N2 t]
  have hx : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt x (F (x t)) t := by
    intro t ht
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa [x, F] using h.hasDerivAt_source t ht
    · simpa [x, F] using h.hasDerivAt_sink t ht
  have key := MetaMathlibExt.orthant_invariant_of_boundary_nonneg hF hbd (convex_Ici 0) hx
    (Set.mem_Ici.2 le_rfl) (by intro i; fin_cases i <;> simpa [x])
  exact ⟨by simpa [x] using key t ht ht 0, by simpa [x] using key t ht ht 1⟩

private theorem IsSolution.total_le (hr1 : 0 < r1) (hK1 : 0 < K1) (hs2 : 0 < s2)
    (h : IsSolution r1 K1 s2 d12 d21 N1 N2) {t : ℝ} (ht : 0 ≤ t) :
    N1 t + N2 t ≤ max (N1 0 + N2 0) ((r1 + s2) ^ 2 * K1 / (4 * r1) / s2) := by
  set C := (r1 + s2) ^ 2 * K1 / (4 * r1) with hC
  have hderiv : ∀ τ, 0 ≤ τ → HasDerivWithinAt (fun τ => N1 τ + N2 τ - C / s2)
      (r1 * N1 τ * (1 - N1 τ / K1) - s2 * N2 τ) (Set.Ici 0) τ := by
    intro τ hτ
    have := ((h.hasDerivAt_source τ hτ).add (h.hasDerivAt_sink τ hτ)).sub_const (C / s2)
    convert this.hasDerivWithinAt using 1
    ring
  have hbound : ∀ τ, 0 ≤ τ → r1 * N1 τ * (1 - N1 τ / K1) - s2 * N2 τ ≤
      -s2 * (N1 τ + N2 τ - C / s2) := by
    intro τ _
    have hsq : r1 * N1 τ * (1 - N1 τ / K1) + s2 * N1 τ ≤ C := by
      have hK1' : K1 ≠ 0 := hK1.ne'
      have hr1' : r1 ≠ 0 := hr1.ne'
      have key : C - (r1 * N1 τ * (1 - N1 τ / K1) + s2 * N1 τ) =
          r1 / K1 * (N1 τ - (r1 + s2) * K1 / (2 * r1)) ^ 2 := by
        rw [hC]; field_simp; ring
      have : 0 ≤ r1 / K1 * (N1 τ - (r1 + s2) * K1 / (2 * r1)) ^ 2 := by positivity
      linarith
    have : -s2 * (N1 τ + N2 τ - C / s2) = C - s2 * N1 τ - s2 * N2 τ := by
      field_simp
      ring
    rw [this]
    linarith
  have := le_exp_mul_of_hasDerivWithinAt_Ici hderiv hbound ht
  have hexp : Real.exp (-s2 * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hexp0 : 0 < Real.exp (-s2 * t) := Real.exp_pos _
  rcases le_or_gt (N1 0 + N2 0 - C / s2) 0 with h0 | h0
  · have : Real.exp (-s2 * t) * (N1 0 + N2 0 - C / s2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hexp0.le h0
    exact le_max_of_le_right (by linarith)
  · have : Real.exp (-s2 * t) * (N1 0 + N2 0 - C / s2) ≤ N1 0 + N2 0 - C / s2 := by
      nlinarith
    exact le_max_of_le_left (by linarith)

private theorem abs_rate_le (hr1 : 0 < r1) (hK1 : 0 < K1) (hd12 : 0 ≤ d12) (hd21 : 0 ≤ d21)
    {x y B : ℝ} (hx : 0 ≤ x) (hxB : x ≤ B) (hy : 0 ≤ y) (hyB : y ≤ B) :
    |r1 * x * (1 - x / K1) - d12 * x + d21 * y| ≤ (r1 + r1 / K1 * B + d12 + d21) * B := by
  have hB : 0 ≤ B := hx.trans hxB
  have hq : 0 ≤ r1 / K1 := div_nonneg hr1.le hK1.le
  have e : r1 * x * (1 - x / K1) = r1 * x - r1 / K1 * (x * x) := by field_simp
  have hxx : x * x ≤ B * B := mul_le_mul hxB hxB hx hB
  rw [e, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hxx hq, mul_le_mul_of_nonneg_left hxB hd12,
      mul_nonneg hr1.le hx, mul_nonneg hd21 hy, mul_nonneg hr1.le hB, mul_nonneg hd21 hB]
  · nlinarith [mul_le_mul_of_nonneg_left hxB hr1.le, mul_le_mul_of_nonneg_left hyB hd21,
      mul_nonneg hq (mul_nonneg hx hx), mul_nonneg hd12 hx, mul_nonneg hq (mul_nonneg hB hB),
      mul_nonneg hd12 hB]

private theorem IsSolution.abs_fst_sub_le (hr1 : 0 < r1) (hK1 : 0 < K1) (hs2 : 0 < s2)
    (hd12 : 0 ≤ d12) (hd21 : 0 ≤ d21) (h : IsSolution r1 K1 s2 d12 d21 N1 N2)
    (h1 : 0 ≤ N1 0) (h2 : 0 ≤ N2 0) :
    ∃ M, ∀ s t, 0 ≤ s → s ≤ t → |N1 t - N1 s| ≤ M * (t - s) := by
  set B := max (N1 0 + N2 0) ((r1 + s2) ^ 2 * K1 / (4 * r1) / s2)
  have hM : ∀ τ, 0 ≤ τ → ‖r1 * N1 τ * (1 - N1 τ / K1) - d12 * N1 τ + d21 * N2 τ‖ ≤
      (r1 + r1 / K1 * B + d12 + d21) * B := by
    intro τ hτ
    obtain ⟨p, q⟩ := h.nonneg hd12 hd21 h1 h2 hτ
    have := h.total_le hr1 hK1 hs2 hτ
    rw [Real.norm_eq_abs]
    exact abs_rate_le hr1 hK1 hd12 hd21 p (by linarith) q (by linarith)
  refine ⟨(r1 + r1 / K1 * B + d12 + d21) * B, fun s t hs hst => ?_⟩
  have := MathlibExt.Analysis.ODE.BarrierDissipation.norm_sub_le_of_deriv (f := N1)
    (fun τ hτ => (h.hasDerivAt_source τ hτ).hasDerivWithinAt) hM hs hst
  simpa [Real.norm_eq_abs] using this

private theorem IsSolution.fst_pos (hr1 : 0 < r1) (hK1 : 0 < K1) (hs2 : 0 < s2)
    (hd12 : 0 ≤ d12) (hd21 : 0 ≤ d21) (h : IsSolution r1 K1 s2 d12 d21 N1 N2)
    (h1 : 0 < N1 0) (h2 : 0 ≤ N2 0) {t : ℝ} (ht : 0 ≤ t) : 0 < N1 t := by
  set B := max (N1 0 + N2 0) ((r1 + s2) ^ 2 * K1 / (4 * r1) / s2)
  have hu : ∀ τ, 0 ≤ τ → HasDerivWithinAt (fun τ => -N1 τ)
      (-(r1 * N1 τ * (1 - N1 τ / K1) - d12 * N1 τ + d21 * N2 τ)) (Set.Ici 0) τ :=
    fun τ hτ => (h.hasDerivAt_source τ hτ).neg.hasDerivWithinAt
  have hb : ∀ τ, 0 ≤ τ → -(r1 * N1 τ * (1 - N1 τ / K1) - d12 * N1 τ + d21 * N2 τ) ≤
      -(r1 / K1 * B + d12) * (-N1 τ) := by
    intro τ hτ
    obtain ⟨p, q⟩ := h.nonneg hd12 hd21 h1.le h2 hτ
    have hle : N1 τ ≤ B := by have := h.total_le hr1 hK1 hs2 hτ; linarith
    have hq : 0 ≤ r1 / K1 := div_nonneg hr1.le hK1.le
    have e : r1 * N1 τ * (1 - N1 τ / K1) = r1 * N1 τ - r1 / K1 * (N1 τ * N1 τ) := by
      field_simp
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle p) hq,
      mul_nonneg hr1.le p, mul_nonneg hd21 q]
  have := le_exp_mul_of_hasDerivWithinAt_Ici hu hb ht
  have hexp := Real.exp_pos (-(r1 / K1 * B + d12) * t)
  nlinarith [mul_pos hexp h1]

private theorem IsSolution.snd_pos (hd12 : 0 ≤ d12) (hd21 : 0 ≤ d21)
    (h : IsSolution r1 K1 s2 d12 d21 N1 N2) (h1 : 0 ≤ N1 0) (h2 : 0 < N2 0) {t : ℝ}
    (ht : 0 ≤ t) : 0 < N2 t := by
  have hu : ∀ τ, 0 ≤ τ → HasDerivWithinAt (fun τ => -N2 τ)
      (-(-s2 * N2 τ + d12 * N1 τ - d21 * N2 τ)) (Set.Ici 0) τ :=
    fun τ hτ => (h.hasDerivAt_sink τ hτ).neg.hasDerivWithinAt
  have hb : ∀ τ, 0 ≤ τ → -(-s2 * N2 τ + d12 * N1 τ - d21 * N2 τ) ≤ -(s2 + d21) * (-N2 τ) := by
    intro τ hτ
    obtain ⟨p, -⟩ := h.nonneg hd12 hd21 h1 h2.le hτ
    nlinarith [mul_nonneg hd12 p]
  have := le_exp_mul_of_hasDerivWithinAt_Ici hu hb ht
  have hexp := Real.exp_pos (-(s2 + d21) * t)
  nlinarith [mul_pos hexp h2]

open MathlibExt.Analysis.Calculus (eventually_lt_of_hasDerivAt_pos) in
private theorem IsSolution.exists_pos (hr1 : 0 < r1) (hK1 : 0 < K1) (hs2 : 0 < s2)
    (hd12 : 0 < d12) (hd21 : 0 ≤ d21) (h : IsSolution r1 K1 s2 d12 d21 N1 N2)
    (h1 : 0 ≤ N1 0) (h2 : 0 ≤ N2 0) (hstart : 0 < N1 0 ∨ (0 < N2 0 ∧ 0 < d21)) :
    ∃ t0, 0 ≤ t0 ∧ 0 < N1 t0 ∧ 0 < N2 t0 := by
  rcases hstart with h1p | ⟨h2p, hd21p⟩
  · rcases h2.lt_or_eq with h2p | h2z
    · exact ⟨0, le_rfl, h1p, h2p⟩
    · obtain ⟨t, hNt, ht⟩ := ((eventually_lt_of_hasDerivAt_pos (h.hasDerivAt_sink 0 le_rfl)
        (by rw [← h2z]; nlinarith [mul_pos hd12 h1p])).1.and self_mem_nhdsWithin).exists
      rw [← h2z] at hNt
      exact ⟨t, le_of_lt ht, h.fst_pos hr1 hK1 hs2 hd12.le hd21 h1p h2 (le_of_lt ht), hNt⟩
  · rcases h1.lt_or_eq with h1p | h1z
    · exact ⟨0, le_rfl, h1p, h2p⟩
    · obtain ⟨t, hNt, ht⟩ := ((eventually_lt_of_hasDerivAt_pos (h.hasDerivAt_source 0 le_rfl)
        (by rw [← h1z]; nlinarith [mul_pos hd21p h2p])).1.and self_mem_nhdsWithin).exists
      rw [← h1z] at hNt
      exact ⟨t, le_of_lt ht, hNt, h.snd_pos hd12.le hd21 h1 h2p (le_of_lt ht)⟩

private theorem tendsto_zero_of_deriv_le {W W' g : ℝ → ℝ} {k M : ℝ} (hk : 0 < k)
    (hW : ∀ τ, 0 ≤ τ → HasDerivWithinAt W (W' τ) (Set.Ici 0) τ)
    (hW' : ∀ τ, 0 ≤ τ → W' τ ≤ -k * g τ ^ 2)
    (hW0 : ∀ τ, 0 ≤ τ → 0 ≤ W τ) (hg0 : ∀ τ, 0 ≤ τ → 0 ≤ g τ)
    (hgM : ∀ s t, 0 ≤ s → s ≤ t → g t - g s ≤ M * (t - s)) :
    Tendsto g atTop (𝓝 0) := by
  refine MathlibExt.Analysis.ODE.BarrierDissipation.tendsto_zero_of_dissipation (t₀ := 0)
    (m := 0) (M := M) (fun a ha b _ hab => ?_) hW0 hg0 hgM fun ε hε => ?_
  · have := MathlibExt.Analysis.ODE.BarrierDissipation.le_sub_of_deriv_le (c := 0) ha hab hW
      fun τ hτ => by have := hW' τ (le_trans ha hτ.1); nlinarith [sq_nonneg (g τ)]
    linarith
  · refine ⟨k * ε ^ 2, by positivity, fun s t hs hst hεg => ?_⟩
    exact MathlibExt.Analysis.ODE.BarrierDissipation.le_sub_of_deriv_le hs hst hW fun τ hτ => by
      have h1 := hW' τ (le_trans hs hτ.1)
      have h2 := hεg τ hτ
      have : ε ^ 2 ≤ g τ ^ 2 := pow_le_pow_left₀ hε.le h2 2
      nlinarith

private theorem tendsto_of_shift {X : Type*} [TopologicalSpace X] {f : ℝ → X} {t0 : ℝ} {L : X}
    (h : Tendsto (fun t => f (t0 + t)) atTop (𝓝 L)) : Tendsto f atTop (𝓝 L) := by
  refine (h.comp (tendsto_atTop_add_const_right atTop (-t0) tendsto_id)).congr fun t => ?_
  simp

end

section

variable {r1 K1 s2 d12 d21 : ℝ} {N1 N2 : ℝ → ℝ}

open MathlibExt.Analysis.ODE.LyapunovIntegral

private theorem orbital_le {a b n1 n2 : ℝ} (hK1 : 0 < K1) (hn1 : 0 < n1) (hn2 : 0 < n2)
    (ha : 0 < a) (hb : 0 < b) (hd12 : 0 < d12) (hd21 : 0 ≤ d21)
    (heq : IsEquilibrium r1 K1 s2 d12 d21 a b) :
    (1 - a / n1) * (r1 * n1 * (1 - n1 / K1) - d12 * n1 + d21 * n2) +
        d21 * b / (d12 * a) * ((1 - b / n2) * (-s2 * n2 + d12 * n1 - d21 * n2)) ≤
      -(r1 / K1) * (n1 - a) ^ 2 := by
  obtain ⟨heq1, heq2⟩ := heq
  have hK' : K1 ≠ 0 := hK1.ne'
  have hn1' : n1 ≠ 0 := hn1.ne'
  have hn2' : n2 ≠ 0 := hn2.ne'
  have ha' : a ≠ 0 := ha.ne'
  have hb' : b ≠ 0 := hb.ne'
  have q1 : r1 * (1 - a / K1) - d12 + d21 * b / a = 0 := by
    have : r1 * (1 - a / K1) - d12 + d21 * b / a =
        (r1 * a * (1 - a / K1) - d12 * a + d21 * b) / a := by
      field_simp
    rw [this, heq1, zero_div]
  have q2 : -s2 - d21 + d12 * a / b = 0 := by
    have : -s2 - d21 + d12 * a / b = (-s2 * b + d12 * a - d21 * b) / b := by
      field_simp
      ring
    rw [this, heq2, zero_div]
  have h1 : r1 * (1 - n1 / K1) - d12 + d21 * n2 / n1 =
      -(r1 / K1) * (n1 - a) + d21 * (n2 / n1 - b / a) := by
    linear_combination q1
  have h2 : -s2 - d21 + d12 * n1 / n2 = d12 * (n1 / n2 - a / b) := by
    linear_combination q2
  have e1 : (1 - a / n1) * (r1 * n1 * (1 - n1 / K1) - d12 * n1 + d21 * n2) =
      (n1 - a) * (r1 * (1 - n1 / K1) - d12 + d21 * n2 / n1) := by
    field_simp
  have e2 : (1 - b / n2) * (-s2 * n2 + d12 * n1 - d21 * n2) =
      (n2 - b) * (-s2 - d21 + d12 * n1 / n2) := by
    field_simp
    ring
  rw [e1, e2, h1, h2]
  have key : d21 * (n1 - a) * (n2 / n1 - b / a) +
      d21 * b / (d12 * a) * ((n2 - b) * (d12 * (n1 / n2 - a / b))) =
      -(d21 * b * a * b * (n1 * b - n2 * a) ^ 2 / (a * b * n1 * n2 * a * b)) := by
    field_simp
    ring
  have hnonpos : -(d21 * b * a * b * (n1 * b - n2 * a) ^ 2 / (a * b * n1 * n2 * a * b)) ≤ 0 := by
    have : 0 ≤ d21 * b * a * b * (n1 * b - n2 * a) ^ 2 / (a * b * n1 * n2 * a * b) := by
      positivity
    linarith
  nlinarith [key, hnonpos]

private theorem IsSolution.lyapunov (hr1 : 0 < r1) (hK1 : 0 < K1) (hs2 : 0 < s2)
    (hd12 : 0 < d12) (hd21 : 0 ≤ d21) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (heq : IsEquilibrium r1 K1 s2 d12 d21 a b) (h : IsSolution r1 K1 s2 d12 d21 N1 N2)
    (h1 : 0 < N1 0) (h2 : 0 < N2 0) :
    ∃ V' : ℝ → ℝ,
      (∀ τ, 0 ≤ τ → HasDerivWithinAt (fun t => lyapunovIntegral id a (N1 t) +
        d21 * b / (d12 * a) * lyapunovIntegral id b (N2 t)) (V' τ) (Set.Ici 0) τ) ∧
      (∀ τ, 0 ≤ τ → V' τ ≤ -(r1 / K1) * (N1 τ - a) ^ 2) ∧
      ∀ τ, 0 ≤ τ → 0 ≤ lyapunovIntegral id a (N1 τ) ∧ 0 ≤ lyapunovIntegral id b (N2 τ) := by
  have hp1 : ∀ τ, 0 ≤ τ → 0 < N1 τ := fun τ hτ =>
    h.fst_pos hr1 hK1 hs2 hd12.le hd21 h1 h2.le hτ
  have hp2 : ∀ τ, 0 ≤ τ → 0 < N2 τ := fun τ hτ => h.snd_pos hd12.le hd21 h1.le h2 hτ
  have hc : ContinuousOn (id : ℝ → ℝ) (Set.Ioi 0) := continuousOn_id
  have hp : ∀ x : ℝ, 0 < x → 0 < id x := fun x hx => hx
  have hm : StrictMonoOn (id : ℝ → ℝ) (Set.Ioi 0) := strictMono_id.strictMonoOn _
  refine ⟨fun τ => (1 - a / N1 τ) * (r1 * N1 τ * (1 - N1 τ / K1) - d12 * N1 τ + d21 * N2 τ) +
      d21 * b / (d12 * a) * ((1 - b / N2 τ) * (-s2 * N2 τ + d12 * N1 τ - d21 * N2 τ)),
    fun τ hτ => ?_, fun τ hτ => orbital_le hK1 (hp1 τ hτ) (hp2 τ hτ) ha hb hd12 hd21 heq,
    fun τ hτ => ⟨lyapunovIntegral_nonneg hc hp hm ha (hp1 τ hτ),
      lyapunovIntegral_nonneg hc hp hm hb (hp2 τ hτ)⟩⟩
  have d1 := (hasDerivAt_lyapunovIntegral hc hp ha (hp1 τ hτ)).comp τ (h.hasDerivAt_source τ hτ)
  have d2 := (hasDerivAt_lyapunovIntegral hc hp hb (hp2 τ hτ)).comp τ (h.hasDerivAt_sink τ hτ)
  have := (d1.add (d2.const_mul (d21 * b / (d12 * a)))).hasDerivWithinAt (s := Set.Ici 0)
  convert this using 1
  · funext x
    simp [Function.comp]
  · simp only [id]

private theorem IsSolution.tendsto_of_pos (hr1 : 0 < r1) (hK1 : 0 < K1) (hs2 : 0 < s2)
    (hd12 : 0 < d12) (hd21 : 0 ≤ d21) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (heq : IsEquilibrium r1 K1 s2 d12 d21 a b) (hba : b = d12 / (s2 + d21) * a)
    (h : IsSolution r1 K1 s2 d12 d21 N1 N2) (h1 : 0 < N1 0) (h2 : 0 < N2 0) :
    Tendsto (fun t => (N1 t, N2 t)) atTop (𝓝 (a, b)) := by
  obtain ⟨V', hV, hV', hV0⟩ := h.lyapunov hr1 hK1 hs2 hd12 hd21 ha hb heq h1 h2
  obtain ⟨M, hM⟩ := h.abs_fst_sub_le hr1 hK1 hs2 hd12.le hd21 h1.le h2.le
  have hα : 0 ≤ d21 * b / (d12 * a) := by positivity
  have hg : Tendsto (fun t => |N1 t - a|) atTop (𝓝 0) := by
    refine tendsto_zero_of_deriv_le (k := r1 / K1) (M := M) (by positivity) hV
      (fun τ hτ => by rw [sq_abs]; exact hV' τ hτ) (fun τ hτ => ?_) (fun τ _ => abs_nonneg _)
      fun s t hs hst => ?_
    · have := hV0 τ hτ
      nlinarith [mul_nonneg hα this.2]
    · have h3 := hM s t hs hst
      have h4 := abs_sub_abs_le_abs_sub (N1 t - a) (N1 s - a)
      rw [sub_sub_sub_cancel_right] at h4
      linarith
  have h1' : Tendsto N1 atTop (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs] using hg
  have hc : 0 < s2 + d21 := by linarith
  have h2' : Tendsto N2 atTop (𝓝 b) := by
    refine tendsto_of_hasDerivAt_mul_sub (a := s2 + d21) (w := fun t => d12 / (s2 + d21) * N1 t)
      hc (fun t ht => ?_) ?_
    · convert h.hasDerivAt_sink t ht using 1
      field_simp
      ring
    · rw [hba]
      exact h1'.const_mul _
  exact h1'.prodMk_nhds h2'

private theorem IsSolution.tendsto_eq (hr1 : 0 < r1) (hK1 : 0 < K1) (hs2 : 0 < s2)
    (hd12 : 0 < d12) (hd21 : 0 ≤ d21) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (heq : IsEquilibrium r1 K1 s2 d12 d21 a b) (hba : b = d12 / (s2 + d21) * a)
    (h : IsSolution r1 K1 s2 d12 d21 N1 N2) (h1 : 0 ≤ N1 0) (h2 : 0 ≤ N2 0)
    (hstart : 0 < N1 0 ∨ (0 < N2 0 ∧ 0 < d21)) :
    Tendsto (fun t => (N1 t, N2 t)) atTop (𝓝 (a, b)) := by
  obtain ⟨t0, ht0, hp1, hp2⟩ := h.exists_pos hr1 hK1 hs2 hd12 hd21 h1 h2 hstart
  exact tendsto_of_shift (f := fun t => (N1 t, N2 t)) (t0 := t0)
    ((h.shift ht0).tendsto_of_pos hr1 hK1 hs2 hd12 hd21 ha hb heq hba (by simpa using hp1)
      (by simpa using hp2))

private theorem IsSolution.tendsto_zero (hr1 : 0 < r1) (hK1 : 0 < K1) (hs2 : 0 < s2)
    (hd12 : 0 < d12) (hd21 : 0 ≤ d21) (hθ : r1 ≤ theta s2 d12 d21)
    (h : IsSolution r1 K1 s2 d12 d21 N1 N2) (h1 : 0 ≤ N1 0) (h2 : 0 ≤ N2 0) :
    Tendsto (fun t => (N1 t, N2 t)) atTop (𝓝 (0, 0)) := by
  have hc : 0 < s2 + d21 := by linarith
  obtain ⟨M, hM⟩ := h.abs_fst_sub_le hr1 hK1 hs2 hd12.le hd21 h1 h2
  have hW : ∀ τ, 0 ≤ τ → HasDerivWithinAt (fun t => N1 t + d21 / (s2 + d21) * N2 t)
      ((r1 - theta s2 d12 d21) * N1 τ - r1 / K1 * N1 τ ^ 2) (Set.Ici 0) τ := by
    intro τ hτ
    have := ((h.hasDerivAt_source τ hτ).add
      ((h.hasDerivAt_sink τ hτ).const_mul (d21 / (s2 + d21)))).hasDerivWithinAt (s := Set.Ici 0)
    convert this using 1
    unfold theta
    field_simp
    ring
  have hg : Tendsto N1 atTop (𝓝 0) := by
    refine tendsto_zero_of_deriv_le (k := r1 / K1) (M := M) (by positivity) hW (fun τ hτ => ?_)
      (fun τ hτ => ?_) (fun τ hτ => (h.nonneg hd12.le hd21 h1 h2 hτ).1) fun s t hs hst => ?_
    · have := (h.nonneg hd12.le hd21 h1 h2 hτ).1
      have : (r1 - theta s2 d12 d21) * N1 τ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) this
      linarith
    · obtain ⟨p, q⟩ := h.nonneg hd12.le hd21 h1 h2 hτ
      positivity
    · have := hM s t hs hst
      linarith [le_abs_self (N1 t - N1 s)]
  have h2' : Tendsto N2 atTop (𝓝 0) := by
    refine tendsto_of_hasDerivAt_mul_sub (a := s2 + d21) (w := fun t => d12 / (s2 + d21) * N1 t)
      hc (fun t ht => ?_) ?_
    · convert h.hasDerivAt_sink t ht using 1
      field_simp
      ring
    · simpa using hg.const_mul (d12 / (s2 + d21))
  exact hg.prodMk_nhds h2'

private theorem IsSolution.fst_eq_zero (hr1 : 0 < r1) (hK1 : 0 < K1) (hs2 : 0 < s2)
    (hd12 : 0 ≤ d12) (h : IsSolution r1 K1 s2 d12 0 N1 N2) (h1 : N1 0 = 0) (h2 : 0 ≤ N2 0)
    {t : ℝ} (ht : 0 ≤ t) : N1 t = 0 := by
  set B := max (N1 0 + N2 0) ((r1 + s2) ^ 2 * K1 / (4 * r1) / s2)
  have bound : ∀ x ∈ Set.Ico 0 t, ‖r1 * N1 x * (1 - N1 x / K1) - d12 * N1 x + 0 * N2 x‖ ≤
      (r1 + r1 / K1 * B + d12) * ‖N1 x‖ + 0 := by
    intro x hx
    obtain ⟨p, q⟩ := h.nonneg hd12 le_rfl h1.ge h2 hx.1
    have hle : N1 x ≤ B := by have := h.total_le hr1 hK1 hs2 hx.1; linarith
    have hq : 0 ≤ r1 / K1 := div_nonneg hr1.le hK1.le
    have e : r1 * N1 x * (1 - N1 x / K1) - d12 * N1 x + 0 * N2 x =
        N1 x * (r1 - r1 / K1 * N1 x - d12) := by
      field_simp
      ring
    rw [e, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg p, add_zero, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ p
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hle hq, mul_nonneg hq p]
  have := norm_le_gronwallBound_of_norm_deriv_right_le (f := N1) (δ := 0) (ε := 0)
    (fun x hx => (h.hasDerivAt_source x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (h.hasDerivAt_source x hx.1).hasDerivWithinAt) (by simp [h1]) bound t
    ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at this
  exact norm_le_zero_iff.1 this

private theorem IsSolution.snd_eq (h : IsSolution r1 K1 s2 d12 d21 N1 N2)
    (hN1 : ∀ t, 0 ≤ t → N1 t = 0) {t : ℝ} (ht : 0 ≤ t) :
    N2 t = N2 0 * Real.exp (-(s2 + d21) * t) := by
  have hφ : ∀ τ, 0 ≤ τ → HasDerivAt (fun τ => N2 τ * Real.exp ((s2 + d21) * τ)) 0 τ := by
    intro τ hτ
    have := (h.hasDerivAt_sink τ hτ).mul (((hasDerivAt_id τ).const_mul (s2 + d21)).exp)
    convert this using 1
    · funext x
      simp
    · rw [hN1 τ hτ]
      simp only [id]
      ring
  have hconst := constant_of_has_deriv_right_zero
    (f := fun τ => N2 τ * Real.exp ((s2 + d21) * τ)) (a := 0) (b := t)
    (fun τ hτ => (hφ τ hτ.1).continuousAt.continuousWithinAt)
    (fun τ hτ => (hφ τ hτ.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simp only [mul_zero, Real.exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← Real.exp_add, show (s2 + d21) * t + -(s2 + d21) * t = 0 by ring,
    Real.exp_zero, mul_one]

end

section

variable {r1 K1 s2 d12 d21 : ℝ}

open MathlibExt.Analysis.ODE.LyapunovIntegral

private theorem IsEquilibrium.eq (hc : 0 < s2 + d21) {x y : ℝ}
    (h : IsEquilibrium r1 K1 s2 d12 d21 x y) :
    y = d12 / (s2 + d21) * x ∧ x * (r1 * (1 - x / K1) - theta s2 d12 d21) = 0 := by
  obtain ⟨h1, h2⟩ := h
  have hc' : s2 + d21 ≠ 0 := hc.ne'
  have hy : y = d12 / (s2 + d21) * x := by
    field_simp
    linarith
  refine ⟨hy, ?_⟩
  rw [hy] at h1
  rw [← h1]
  unfold theta
  field_simp
  ring

private theorem isEquilibrium_of (hc : 0 < s2 + d21) {x y : ℝ} (hy : y = d12 / (s2 + d21) * x)
    (hx : x * (r1 * (1 - x / K1) - theta s2 d12 d21) = 0) :
    IsEquilibrium r1 K1 s2 d12 d21 x y := by
  have hc' : s2 + d21 ≠ 0 := hc.ne'
  refine ⟨?_, ?_⟩
  · rw [← hx, hy]
    unfold theta
    field_simp
    ring
  · rw [hy]
    field_simp
    ring

private theorem eqSource_eq :
    eqSource r1 K1 s2 d12 d21 = K1 * (1 - theta s2 d12 d21 / r1) := by
  unfold eqSource theta
  rw [div_div, mul_comm (s2 + d21) r1]

private theorem stable (hr1 : 0 < r1) (hK1 : 0 < K1) (hs2 : 0 < s2) (hd12 : 0 < d12)
    (hd21 : 0 < d21) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (heq : IsEquilibrium r1 K1 s2 d12 d21 a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ N1 N2 : ℝ → ℝ, IsSolution r1 K1 s2 d12 d21 N1 N2 →
      dist (N1 0, N2 0) (a, b) < δ → ∀ t, 0 ≤ t → dist (N1 t, N2 t) (a, b) < ε := by
  have hc : ContinuousOn (id : ℝ → ℝ) (Set.Ioi 0) := continuousOn_id
  have hp : ∀ x : ℝ, 0 < x → 0 < id x := fun x hx => hx
  have hm : StrictMonoOn (id : ℝ → ℝ) (Set.Ioi 0) := strictMono_id.strictMonoOn _
  have hα : 0 < d21 * b / (d12 * a) := by positivity
  obtain ⟨ε', hε'pos, hε'ε, hε'a, hε'b⟩ : ∃ ε', 0 < ε' ∧ ε' ≤ ε ∧ ε' < a ∧ ε' < b :=
    ⟨min ε (min a b / 2), by positivity, min_le_left _ _,
      lt_of_le_of_lt (min_le_right _ _) (by have := min_le_left a b; linarith),
      lt_of_le_of_lt (min_le_right _ _) (by have := min_le_right a b; linarith)⟩
  have hη1 : 0 < min (lyapunovIntegral id a (a - ε')) (lyapunovIntegral id a (a + ε')) :=
    lt_min (lyapunovIntegral_pos hc hp hm ha (by linarith) (by linarith))
      (lyapunovIntegral_pos hc hp hm ha (by linarith) (by linarith))
  have hη2 : 0 < min (lyapunovIntegral id b (b - ε')) (lyapunovIntegral id b (b + ε')) :=
    lt_min (lyapunovIntegral_pos hc hp hm hb (by linarith) (by linarith))
      (lyapunovIntegral_pos hc hp hm hb (by linarith) (by linarith))
  obtain ⟨η, hη, hηa, hηb⟩ : ∃ η > 0,
      η ≤ min (lyapunovIntegral id a (a - ε')) (lyapunovIntegral id a (a + ε')) ∧
      η ≤ d21 * b / (d12 * a) *
        min (lyapunovIntegral id b (b - ε')) (lyapunovIntegral id b (b + ε')) :=
    ⟨_, lt_min hη1 (mul_pos hα hη2), min_le_left _ _, min_le_right _ _⟩
  have hcont : ContinuousAt (fun p : ℝ × ℝ => lyapunovIntegral id a p.1 +
      d21 * b / (d12 * a) * lyapunovIntegral id b p.2) (a, b) := by
    have h1 : ContinuousAt (fun p : ℝ × ℝ => lyapunovIntegral id a p.1) (a, b) :=
      ContinuousAt.comp (f := Prod.fst) (x := (a, b))
        (hasDerivAt_lyapunovIntegral hc hp ha ha).continuousAt continuousAt_fst
    have h2 : ContinuousAt (fun p : ℝ × ℝ => lyapunovIntegral id b p.2) (a, b) :=
      ContinuousAt.comp (f := Prod.snd) (x := (a, b))
        (hasDerivAt_lyapunovIntegral hc hp hb hb).continuousAt continuousAt_snd
    exact h1.add (continuousAt_const.mul h2)
  obtain ⟨δ0, hδ0, hδ0'⟩ := Metric.continuousAt_iff.1 hcont η hη
  refine ⟨min δ0 ε', lt_min hδ0 hε'pos, fun N1 N2 h hd t ht => ?_⟩
  have hd0 : dist (N1 0, N2 0) (a, b) < δ0 := lt_of_lt_of_le hd (min_le_left _ _)
  have hd1 : dist (N1 0, N2 0) (a, b) < ε' := lt_of_lt_of_le hd (min_le_right _ _)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hd1
  have h1 : 0 < N1 0 := by have := (abs_lt.1 hd1.1).1; simp only at this; linarith
  have h2 : 0 < N2 0 := by have := (abs_lt.1 hd1.2).1; simp only at this; linarith
  have hV0 : lyapunovIntegral id a (N1 0) + d21 * b / (d12 * a) * lyapunovIntegral id b (N2 0) <
      η := by
    have := hδ0' hd0
    simp only [lyapunovIntegral_self, mul_zero, add_zero, Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  obtain ⟨V', hV, hV', hVnn⟩ := h.lyapunov hr1 hK1 hs2 hd12 hd21.le ha hb heq h1 h2
  have hmono : lyapunovIntegral id a (N1 t) + d21 * b / (d12 * a) * lyapunovIntegral id b (N2 t) ≤
      lyapunovIntegral id a (N1 0) + d21 * b / (d12 * a) * lyapunovIntegral id b (N2 0) := by
    have := MathlibExt.Analysis.ODE.BarrierDissipation.le_sub_of_deriv_le (c := 0) le_rfl ht hV
      fun τ hτ => by
        have := hV' τ hτ.1
        nlinarith [mul_nonneg (div_pos hr1 hK1).le (sq_nonneg (N1 τ - a))]
    simpa using this
  obtain ⟨hn1, hn2⟩ := hVnn t ht
  have hp1 := h.fst_pos hr1 hK1 hs2 hd12.le hd21.le h1 h2.le ht
  have hp2 := h.snd_pos hd12.le hd21.le h1.le h2 ht
  have hA : lyapunovIntegral id a (N1 t) < η := by nlinarith [mul_nonneg hα.le hn2]
  have hB : d21 * b / (d12 * a) * lyapunovIntegral id b (N2 t) <
      d21 * b / (d12 * a) *
        min (lyapunovIntegral id b (b - ε')) (lyapunovIntegral id b (b + ε')) := by
    linarith
  have hB' := lt_of_mul_lt_mul_left hB hα.le
  have e1 : |N1 t - a| < ε' := abs_sub_lt_of_lyapunovIntegral_lt hc hp hm ha hε'pos hε'a hp1
    (lt_of_lt_of_le hA (hηa.trans (min_le_left _ _)))
    (lt_of_lt_of_le hA (hηa.trans (min_le_right _ _)))
  have e2 : |N2 t - b| < ε' := abs_sub_lt_of_lyapunovIntegral_lt hc hp hm hb hε'pos hε'b hp2
    (lt_of_lt_of_le hB' (min_le_left _ _)) (lt_of_lt_of_le hB' (min_le_right _ _))
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
  exact ⟨by simp only; linarith, by simp only; linarith⟩

end

/-- **Source–sink persistence threshold.** In the continuous-time Holt–Pulliam two-patch
source–sink model `N1' = r1 * N1 * (1 - N1 / K1) - d12 * N1 + d21 * N2`,
`N2' = -s2 * N2 + d12 * N1 - d21 * N2` (a solution satisfies both equations at every `t ≥ 0`;
an equilibrium makes both right-hand sides vanish), with logistic source growth `r1 > 0`,
carrying capacity `K1 > 0`, sink mortality `s2 > 0`, emigration `d12 > 0` and return dispersal
`d21 ≥ 0`, the critical source-loss rate `θ = d12 * s2 / (s2 + d21)` is positive.
If `r1 ≤ θ`, the origin is the
unique nonnegative equilibrium and attracts every solution starting in the nonnegative
quadrant. If `r1 > θ`, there is a unique strictly positive equilibrium with
`N1* = K1 * (1 - d12 * s2 / (r1 * (s2 + d21)))` and `N2* = d12 / (s2 + d21) * N1*`. When
`d21 > 0` it is globally asymptotically stable on the quadrant minus the origin; when
`d21 = 0` it attracts every solution with `N1 0 > 0`, while solutions starting on the axis
`N1 = 0` stay there and decay exponentially to the origin. When
`s2 * (1 + d12 / (s2 + d21)) < r1`, total abundance exceeds carrying capacity,
`N1* + N2* > K1`. Trajectories in `[0, ∞)^2` are solutions starting there; `-s2 < 0` is
`hs2`.

Sources: R. D. Holt, "Population dynamics in two-patch environments: Some anomalous
consequences of an optimal habitat distribution", Theoretical Population Biology 28(2)
(1985), 181–208, Sec. 2, https://doi.org/10.1016/0040-5809(85)90027-9; H. R. Pulliam,
"Sources, Sinks, and Population Regulation", The American Naturalist 132(5) (1988),
652–661, Sec. "A Simple Model" (the discrete-time source–sink framework; background for
the continuous-time model above), https://doi.org/10.1086/284880. -/
theorem source_sink_persistence_threshold
    (r1 K1 s2 d12 d21 : ℝ)
    (hr1 : 0 < r1) (hK1 : 0 < K1) (hs2 : 0 < s2) (hd12 : 0 < d12) (hd21 : 0 ≤ d21) :
    0 < theta s2 d12 d21 ∧
    (r1 ≤ theta s2 d12 d21 →
      IsEquilibrium r1 K1 s2 d12 d21 0 0 ∧
      (∀ N1 N2 : ℝ, 0 ≤ N1 → 0 ≤ N2 →
        IsEquilibrium r1 K1 s2 d12 d21 N1 N2 → N1 = 0 ∧ N2 = 0) ∧
      ∀ N1 N2 : ℝ → ℝ, IsSolution r1 K1 s2 d12 d21 N1 N2 →
        0 ≤ N1 0 → 0 ≤ N2 0 →
        Tendsto (fun t => (N1 t, N2 t)) atTop (𝓝 (0, 0))) ∧
    (r1 > theta s2 d12 d21 →
      ∃ N1s N2s : ℝ, 0 < N1s ∧ 0 < N2s ∧
        N1s = eqSource r1 K1 s2 d12 d21 ∧
        N2s = eqSink r1 K1 s2 d12 d21 ∧
        IsEquilibrium r1 K1 s2 d12 d21 N1s N2s ∧
        (∀ M1 M2 : ℝ, 0 < M1 → 0 < M2 →
          IsEquilibrium r1 K1 s2 d12 d21 M1 M2 → M1 = N1s ∧ M2 = N2s) ∧
        (0 < d21 →
          (∀ ε > 0, ∃ δ > 0, ∀ N1 N2 : ℝ → ℝ,
            IsSolution r1 K1 s2 d12 d21 N1 N2 →
            0 ≤ N1 0 → 0 ≤ N2 0 → (N1 0, N2 0) ≠ (0, 0) →
            dist (N1 0, N2 0) (N1s, N2s) < δ →
            ∀ t, 0 ≤ t → dist (N1 t, N2 t) (N1s, N2s) < ε) ∧
          ∀ N1 N2 : ℝ → ℝ, IsSolution r1 K1 s2 d12 d21 N1 N2 →
            0 ≤ N1 0 → 0 ≤ N2 0 → (N1 0, N2 0) ≠ (0, 0) →
            Tendsto (fun t => (N1 t, N2 t)) atTop (𝓝 (N1s, N2s))) ∧
        (d21 = 0 →
          (∀ N1 N2 : ℝ → ℝ, IsSolution r1 K1 s2 d12 d21 N1 N2 →
            0 < N1 0 → 0 ≤ N2 0 →
            Tendsto (fun t => (N1 t, N2 t)) atTop (𝓝 (N1s, N2s))) ∧
          ∀ N1 N2 : ℝ → ℝ, IsSolution r1 K1 s2 d12 d21 N1 N2 →
            N1 0 = 0 → 0 ≤ N2 0 →
            (∀ t, 0 ≤ t → N1 t = 0) ∧
            (∀ t, 0 ≤ t → N2 t = N2 0 * Real.exp (-(s2 + d21) * t)) ∧
            Tendsto (fun t => (N1 t, N2 t)) atTop (𝓝 (0, 0))) ∧
        (s2 * (1 + d12 / (s2 + d21)) < r1 → N1s + N2s > K1)) := by
  have hc : 0 < s2 + d21 := by linarith
  have hθpos : 0 < theta s2 d12 d21 := by unfold theta; positivity
  refine ⟨hθpos, fun hθ => ⟨⟨by ring, by ring⟩, fun N1 N2 h1 h2 he => ?_,
    fun N1 N2 h h1 h2 => h.tendsto_zero hr1 hK1 hs2 hd12 hd21 hθ h1 h2⟩, fun hθ => ?_⟩
  · obtain ⟨hy, hx⟩ := he.eq hc
    have hN1 : N1 = 0 := by
      rcases mul_eq_zero.1 hx with h0 | h0
      · exact h0
      · have hq : 0 < r1 / K1 := div_pos hr1 hK1
        have e : r1 * (1 - N1 / K1) - theta s2 d12 d21 =
            (r1 - theta s2 d12 d21) - r1 / K1 * N1 := by ring
        rw [e] at h0
        refine le_antisymm ?_ h1
        by_contra hcon
        push Not at hcon
        nlinarith [mul_pos hq hcon]
    exact ⟨hN1, by rw [hy, hN1, mul_zero]⟩
  have hq : theta s2 d12 d21 / r1 < 1 := (div_lt_one hr1).2 hθ
  have hapos : 0 < eqSource r1 K1 s2 d12 d21 := by
    rw [eqSource_eq]
    exact mul_pos hK1 (by linarith)
  have hba : eqSink r1 K1 s2 d12 d21 = d12 / (s2 + d21) * eqSource r1 K1 s2 d12 d21 := rfl
  have hbpos : 0 < eqSink r1 K1 s2 d12 d21 := by rw [hba]; positivity
  have hxa : r1 * (1 - eqSource r1 K1 s2 d12 d21 / K1) - theta s2 d12 d21 = 0 := by
    rw [eqSource_eq]
    field_simp
    ring
  have heq : IsEquilibrium r1 K1 s2 d12 d21 (eqSource r1 K1 s2 d12 d21)
      (eqSink r1 K1 s2 d12 d21) := isEquilibrium_of hc hba (by rw [hxa, mul_zero])
  refine ⟨eqSource r1 K1 s2 d12 d21, eqSink r1 K1 s2 d12 d21, hapos, hbpos, rfl, rfl, heq,
    fun M1 M2 hM1 _ hM => ?_, fun hd21p => ⟨fun ε hε => ?_, fun N1 N2 h h1 h2 hne => ?_⟩,
    fun hd0 => ?_, fun hcond => ?_⟩
  · obtain ⟨hy, hx⟩ := hM.eq hc
    have h0 : r1 * (1 - M1 / K1) - theta s2 d12 d21 = 0 :=
      (mul_eq_zero.1 hx).resolve_left hM1.ne'
    have hM1eq : M1 = eqSource r1 K1 s2 d12 d21 := by
      rw [eqSource_eq]
      have hK1' : K1 ≠ 0 := hK1.ne'
      have hr1' : r1 ≠ 0 := hr1.ne'
      field_simp at h0 ⊢
      linarith
    exact ⟨hM1eq, by rw [hy, hM1eq, hba]⟩
  · obtain ⟨δ, hδ, hδ'⟩ := stable hr1 hK1 hs2 hd12 hd21p hapos hbpos heq hε
    exact ⟨δ, hδ, fun N1 N2 h _ _ _ hd t ht => hδ' N1 N2 h hd t ht⟩
  · have hstart : 0 < N1 0 ∨ (0 < N2 0 ∧ 0 < d21) := by
      rcases h1.lt_or_eq with h1p | h1z
      · exact Or.inl h1p
      · refine Or.inr ⟨lt_of_le_of_ne h2 fun h2z => hne ?_, hd21p⟩
        rw [← h1z, ← h2z]
    exact h.tendsto_eq hr1 hK1 hs2 hd12 hd21 hapos hbpos heq hba h1 h2 hstart
  · subst hd0
    refine ⟨fun N1 N2 h h1 h2 =>
      h.tendsto_eq hr1 hK1 hs2 hd12 hd21 hapos hbpos heq hba h1.le h2 (Or.inl h1),
      fun N1 N2 h h1 h2 => ?_⟩
    have hN1 : ∀ t, 0 ≤ t → N1 t = 0 := fun t ht => h.fst_eq_zero hr1 hK1 hs2 hd12.le h1 h2 ht
    have hN2 : ∀ t, 0 ≤ t → N2 t = N2 0 * Real.exp (-(s2 + 0) * t) := fun t ht =>
      h.snd_eq hN1 ht
    refine ⟨hN1, hN2, ?_⟩
    have hexp : Tendsto (fun t => N2 0 * Real.exp (-(s2 + 0) * t)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (show (0 : ℝ) < s2 + 0 by linarith))
      simpa [neg_mul, Function.comp_def] using this.const_mul (N2 0)
    refine (tendsto_const_nhds.prodMk_nhds hexp).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hN1 t ht, hN2 t ht]
  · have hq0 : 0 < d12 / (s2 + d21) := by positivity
    have hθq : theta s2 d12 d21 = d12 / (s2 + d21) * s2 := by unfold theta; ring
    rw [gt_iff_lt, hba, eqSource_eq, hθq]
    have key : K1 * (1 - d12 / (s2 + d21) * s2 / r1) +
        d12 / (s2 + d21) * (K1 * (1 - d12 / (s2 + d21) * s2 / r1)) - K1 =
        K1 * (d12 / (s2 + d21)) * (r1 - s2 * (1 + d12 / (s2 + d21))) / r1 := by
      field_simp
      ring
    have : 0 < K1 * (d12 / (s2 + d21)) * (r1 - s2 * (1 + d12 / (s2 + d21))) / r1 :=
      div_pos (mul_pos (mul_pos hK1 hq0) (by linarith)) hr1
    linarith

end WantedExt.Biology.HoltPulliamSourceSinkWanted
