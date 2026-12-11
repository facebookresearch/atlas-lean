/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.MichaelisMenten
public import MathlibExt.Analysis.Calculus.SlidingMemoryCaputo

/-! # Periodic fractional Contois chemostat

The proof uses the sliding derivative on the whole periodic extension of each state. The mass
relation holds everywhere, even when the balance equations hold only almost everywhere.
All source locators refer to Elgindy, Al Nuwairan and Ching, *Periodic Fractional Control in
Bioprocesses for Clean Water and Ecosystem Health*, arXiv:2508.01022 (published in AIMS
Mathematics 11 (2026), 1712–1760, DOI: 10.3934/math.2026072).
-/

@[expose] public section

open MeasureTheory Set SlidingMemoryCaputo
open MathlibExt.Biology.Dynamics.MichaelisMenten (mmRate)

namespace PeriodicCaputoChemostat

/-- **Contois growth rate.** For real `μ, K, s, x` the rate is `μ s / (K x + s)`, with `s` the
substrate and `x` the biomass. A zero denominator gives zero in Lean.

Sources: Elgindy, Al Nuwairan and Ching, arXiv:2508.01022, §3, (2). -/
noncomputable def growth (μ K s x : ℝ) : ℝ := mmRate μ (K * x) s

/-- **Fractional balance equations at time t.** For real memory `L`, order `α`, time scale `θ`,
feed `S`, yield `Y`, growth parameters `μ, K`, and real-valued dilution, substrate and biomass
histories `D,s,x`, the sliding derivatives of `s,x` are respectively `θ^(1−α)` times
`D(t)(S−s(t)) − μ(s(t),x(t))x(t)/Y` and `(μ(s(t),x(t))−D(t))x(t)`, with Contois growth.
The equations alone impose no parameter or state bounds; division by zero is totalized to zero.

Sources: Elgindy, Al Nuwairan and Ching, arXiv:2508.01022, §3, (1f)–(1g), (2). -/
def BalancesAt (L α θ S Y μ K : ℝ) (D s x : ℝ → ℝ) (t : ℝ) : Prop :=
  caputo L α s t = θ ^ (1 - α) * (D t * (S - s t) - growth μ K (s t) (x t) * x t / Y) ∧
  caputo L α x t = θ ^ (1 - α) * ((growth μ K (s t) (x t) - D t) * x t)

/-- **Periodic fractional chemostat trajectories.** The period, window length, time scale, feed,
yield and both Contois coefficients are positive and the order lies strictly between zero and one.
The dilution and both states are periodic of that period; the dilution has constant positive
lower and finite upper bounds. Both states are absolutely continuous on compact intervals and
satisfy the substrate and biomass balances almost everywhere. These are dynamics, without the
extra state or mean-dilution constraints of the paper's optimization problem.

Sources: Elgindy, Al Nuwairan and Ching, arXiv:2508.01022, §§2.2–4, (1e)–(1j), (2). -/
structure IsPeriodicSolution (T L α θ S Y μ K : ℝ) (D s x : ℝ → ℝ) : Prop where
  period_pos : 0 < T
  memory_pos : 0 < L
  order_mem : α ∈ Ioo 0 1
  scale_pos : 0 < θ
  feed_pos : 0 < S
  yield_pos : 0 < Y
  growth_pos : 0 < μ
  saturation_pos : 0 < K
  dilution_bounds : ∃ lo hi : ℝ, 0 < lo ∧ ∀ t, D t ∈ Icc lo hi
  dilution_periodic : Function.Periodic D T
  substrate_periodic : Function.Periodic s T
  biomass_periodic : Function.Periodic x T
  substrate_ac : ∀ a b, AbsolutelyContinuousOnInterval s a b
  biomass_ac : ∀ a b, AbsolutelyContinuousOnInterval x a b
  balances : ∀ᵐ t, BalancesAt L α θ S Y μ K D s x t

/-- **Mass-deficit balance.** Let `T,L,θ,S,Y,μ,K` be positive and `0 < α < 1`. Suppose the
`T`-periodic dilution obeys `0 < lo ≤ D(t) ≤ hi` for constants `lo, hi` and every `t`, and the
locally absolutely continuous, `T`-periodic states satisfy the two Contois balances almost
everywhere. Then `z(t) = Y(S−s(t))−x(t)` satisfies the homogeneous relaxation equation
`D_L^α z(t) = −θ^(1−α) D(t) z(t)` almost everywhere.

Sources: Elgindy, Al Nuwairan and Ching, arXiv:2508.01022, §4, (3)–(4). -/
theorem IsPeriodicSolution.deficit_balance {T L α θ S Y μ K : ℝ} {D s x : ℝ → ℝ}
    (h : IsPeriodicSolution T L α θ S Y μ K D s x) :
    ∀ᵐ t, caputo L α (fun r ↦ Y * (S - s r) - x r) t =
      -(θ ^ (1 - α) * D t * (Y * (S - s t) - x t)) := by
  have hf : (fun r ↦ Y * (S - s r) - x r) = (fun r ↦ -Y * s r + Y * S - x r) := by
    funext r; ring
  filter_upwards [ae_affine_sub h.period_pos h.memory_pos h.order_mem.2 h.substrate_periodic
    h.biomass_periodic h.substrate_ac h.biomass_ac (-Y) (Y * S), h.balances] with t ht hb
  rw [hf, ht, hb.1, hb.2]
  field_simp [h.yield_pos.ne']
  ring

/-- **Conservation and scalar reduction.** For a periodic fractional Contois solution with
positive `T,L,θ,S,Y,μ,K`, `0 < α < 1`, bounded periodic dilution with a positive lower bound,
and locally absolutely continuous periodic states satisfying the two balances almost everywhere,
`x(t)=Y(S−s(t))` for every `t`. Almost everywhere, the substrate derivative therefore equals
`θ^(1−α)(D(t)−ν(s(t)))(S−s(t))`, where `ν(s)=μ s/(K Y(S−s)+s)`.

Sources: Elgindy, Al Nuwairan and Ching, arXiv:2508.01022, §4, (3)–(8). -/
theorem IsPeriodicSolution.conservation_reduction {T L α θ S Y μ K : ℝ} {D s x : ℝ → ℝ}
    (h : IsPeriodicSolution T L α θ S Y μ K D s x) :
    (∀ t, x t = Y * (S - s t)) ∧ (∀ᵐ t, caputo L α s t =
      θ ^ (1 - α) * (D t - growth μ K (s t) (Y * (S - s t))) * (S - s t)) := by
  let z := fun t ↦ Y * (S - s t) - x t
  have hz (a b : ℝ) : AbsolutelyContinuousOnInterval z a b := by
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ S) a b :=
      contDiff_const.contDiffOn.absolutelyContinuousOnInterval
    exact ((hc.fun_sub (h.substrate_ac a b)).const_mul Y).fun_sub (h.biomass_ac a b)
  have hp : Function.Periodic z T := fun t ↦ by
    simp [z, h.substrate_periodic t, h.biomass_periodic t]
  obtain ⟨lo, _, hlo, hb⟩ := h.dilution_bounds
  have hθ := Real.rpow_pos_of_pos h.scale_pos (1 - α)
  have hzero := eq_zero_of_relaxation h.period_pos h.memory_pos h.order_mem (mul_pos hθ hlo)
    (ae_of_all _ fun t ↦ mul_le_mul_of_nonneg_left (hb t).1 hθ.le) hp hz h.deficit_balance
  have hx (t : ℝ) : x t = Y * (S - s t) := (sub_eq_zero.mp (hzero t)).symm
  refine ⟨hx, ?_⟩
  filter_upwards [h.balances] with t ht
  rw [ht.1, hx t]
  field_simp [h.yield_pos.ne']

/-- **Equilibria at constant dilution.** Let `S,Y,K > 0` and `0 < d < μ`. Write
`b = d K Y S / (d K Y + μ − d)`. Then `0 < b < S`, its biomass `Y(S−b)` is positive, and
its Contois rate is `d`. For any `L,α`, positive `θ` and real constants `s,x`, the constant
trajectories solve both balances at every time under dilution `d` exactly at washout `(S,0)`
or at the positive equilibrium `(b,Y(S−b))`.

Sources: Elgindy, Al Nuwairan and Ching, arXiv:2508.01022, §§3–4, (1f)–(2), (5)–(9);
the converse classification follows here from the two balances. -/
theorem constant_equilibria (L α : ℝ) {θ S Y μ K d : ℝ} (hθ : 0 < θ) (hS : 0 < S)
    (hY : 0 < Y) (hK : 0 < K) (hd : 0 < d) (hμ : d < μ) :
    let b := d * K * Y * S / (d * K * Y + μ - d)
    0 < b ∧ b < S ∧ 0 < Y * (S - b) ∧ growth μ K b (Y * (S - b)) = d ∧
      ∀ s x : ℝ, (∀ t, BalancesAt L α θ S Y μ K (fun _ ↦ d) (fun _ ↦ s) (fun _ ↦ x) t) ↔
        (s = S ∧ x = 0) ∨ (s = b ∧ x = Y * (S - b)) := by
  intro b
  have hden : 0 < d * K * Y + μ - d := by linarith [mul_pos (mul_pos hd hK) hY]
  have hb : b * (d * K * Y + μ - d) = d * K * Y * S := div_mul_cancel₀ _ hden.ne'
  have hb0 : 0 < b := div_pos (by positivity) hden
  have hbS : b < S := (div_lt_iff₀ hden).2 (by nlinarith [mul_pos hS (sub_pos.2 hμ)])
  have hx0 := mul_pos hY (sub_pos.2 hbS)
  have hg : growth μ K b (Y * (S - b)) = d := by
    change μ * b / (K * (Y * (S - b)) + b) = d
    apply (div_eq_iff (by positivity : K * (Y * (S - b)) + b ≠ 0)).2
    linarith only [hb] -- the denominator equation after expansion
  refine ⟨hb0, hbS, hx0, hg, ?_⟩
  intro s x
  have hθ' := (Real.rpow_pos_of_pos hθ (1 - α)).ne'
  constructor
  · intro he
    obtain ⟨hs, hx⟩ := he 0
    simp only [caputo_const, eq_comm (a := (0 : ℝ)), mul_eq_zero, hθ', false_or] at hs hx
    rcases hx with hx | hx
    · have hg' : growth μ K s x = d := sub_eq_zero.mp hx
      rw [hg'] at hs
      have hmass : x = Y * (S - s) := by
        have h := (eq_div_iff hY.ne').1 (sub_eq_zero.mp hs)
        apply mul_left_cancel₀ hd.ne'
        linarith only [h]
      have hne : K * x + s ≠ 0 := by
        intro hn
        change μ * s / (K * x + s) = d at hg'
        exact hd.ne (by simpa only [hn, div_zero] using hg')
      have hg'' := (div_eq_iff hne).1 (show μ * s / (K * x + s) = d from hg')
      rw [hmass] at hg''
      have hs' : s = b := (eq_div_iff hden.ne').2 (by linarith only [hg''])
      exact Or.inr ⟨hs', hs' ▸ hmass⟩
    · subst x
      simp [hd.ne'] at hs
      exact Or.inl ⟨by linarith, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) t
    · simp [BalancesAt]
    · have hrate : d * (Y * (S - b)) / Y = d * (S - b) :=
        (div_eq_iff hY.ne').2 (by ring)
      simp [BalancesAt, hg, hrate]

end PeriodicCaputoChemostat
