/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import MathlibExt.Analysis.ODE.InvariantRegions
import MathlibExt.Analysis.ODE.ScalarLinearIntegratingFactor
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.MeasureTheory.Integral.IntervalIntegral.IntegralSwap

/-!
# The two-type social distancing epidemic and its well-posedness

A continuum of agents of two types, non-vulnerable and vulnerable (indices `0` and `1` here,
types `1` and `2` in the source), chooses constant activity levels `u ∈ [u_m, u_M]` for an
epidemic wave `[0, T]`. The actions of type `j` form a finite Borel measure `μ j` of mass `n j`
on `[u_m, u_M]` (`IsActionDistribution`). For an agent of type `j` playing `u`, the source's
susceptible and infected probabilities `S j u t` and `I j u t` solve

`S' = -r u S I^f`, `I' = r u S I^f - α j I`, `I^f(t) = ∑ⱼ ∫ u' I j u' t dμ j(u')`,

with `S j u 0 = 1 - I₀` and `I j u 0 = I₀` (`IsSolution`, `freeInfected`).

## Main results

* `existsUnique_solution`: the system has a solution, any two solutions agree for
  `u ∈ [u_m, u_M]` and `t ∈ [0, T]`, and every solution is jointly continuous in `(u, t)` there
  (Proposition 1 of the source).

## Implementation notes

The infected activity masses `w j t = ∫ u I j u t dμ j` and `z t = ∫₀ᵗ I^f` satisfy the
three-dimensional system `z' = w 0 + w 1`, `w j' = r (1 - I₀) κⱼ(z) (w 0 + w 1) - α j w j`, with
`κⱼ(x) = ∫ u² e^{-r x u} dμ j`. Given `z`, every agent's probabilities are explicit:
`S j u t = (1 - I₀) e^{-r u z t}` and `I j u t = e^{-α t} (1 + α ∫₀ᵗ e^{α τ} S j u τ dτ) - S j u t`.
The reduced system is solved by clamping its field to a box, which makes it globally Lipschitz,
and a priori bounds show that the solution never meets the faces of the box on `[0, T]`.
Uniqueness for the original system recovers `z` from the susceptible probability of the most
active agents when `u_M > 0` (when `u_M = 0` the free infected density vanishes), and then
applies uniqueness for the reduced system.

## References

* I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, "Nash Social Distancing Games with Equity
  Constraints: How Inequality Aversion Affects the Spread of Epidemics", arXiv:2009.00146,
  Section 2 (the model and Proposition 1) and Appendix A (its proof).
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace Domains.Biology.Epidemiology.EquityConstrainedDistancing

/-- **Two-type social distancing model.** The data of the epidemic wave and of the costs of the
two-type social distancing game: transmission rate `r > 0`, initial infected probability
`0 < I₀ < 1`, removal rates `α j` (any reals), action bounds `0 ≤ u_m ≤ u_M`, horizon `T ≥ 0`,
masses `n j > 0` of the two types, infection severities `0 < G 0 < G 1`, and interaction
benefits `s j l ≥ 0`. Index `0` is the non-vulnerable type and index `1` the vulnerable type
(types `1` and `2` of the source).

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Section 2. -/
structure Model where
  /-- transmission rate -/
  r : ℝ
  /-- initial infected probability -/
  I₀ : ℝ
  /-- removal rates -/
  α : Fin 2 → ℝ
  /-- minimal activity level -/
  um : ℝ
  /-- maximal activity level -/
  uM : ℝ
  /-- horizon of the epidemic wave -/
  T : ℝ
  /-- masses of the two types -/
  n : Fin 2 → ℝ
  /-- expected severities of infection -/
  G : Fin 2 → ℝ
  /-- benefits of interaction -/
  s : Fin 2 → Fin 2 → ℝ
  r_pos : 0 < r
  I₀_pos : 0 < I₀
  I₀_lt_one : I₀ < 1
  um_nonneg : 0 ≤ um
  um_le_uM : um ≤ uM
  T_nonneg : 0 ≤ T
  n_pos : ∀ j, 0 < n j
  G_pos : 0 < G 0
  G_lt : G 0 < G 1
  s_nonneg : ∀ j l, 0 ≤ s j l

namespace Model

variable (M : Model)

/-- **Action distributions of the two-type distancing model.** A pair `μ` of Borel measures on
`ℝ` describes the actions of the two types when `μ j` has total mass `n j` and vanishes off
`[u_m, u_M]`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Section 2. -/
def IsActionDistribution (μ : Fin 2 → Measure ℝ) : Prop :=
  ∀ j, μ j univ = ENNReal.ofReal (M.n j) ∧ μ j (Icc M.um M.uM)ᶜ = 0

/-- **Free infected density of the two-type distancing epidemic.** For action distributions `μ` and
families `I j u t`, `I^f(t) = ∑ⱼ ∫ u I j u t dμ j(u)`, the density of infected agents in public
places.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Section 2,
equation (2). -/
noncomputable def freeInfected (μ : Fin 2 → Measure ℝ) (I : Fin 2 → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ j, ∫ u, u * I j u t ∂μ j

/-- **Solution of the two-type distancing epidemic.** The families `S j u t` and `I j u t`
solve the system on `[0, T]` for the action distributions `μ`: for every type `j` and action
`u ∈ [u_m, u_M]`, `S j u 0 = 1 - I₀`, `I j u 0 = I₀`, and for `t ∈ [0, T]`,
`S' = -r u S I^f` and `I' = r u S I^f - α j I` (derivatives within `[0, T]`), where
`I^f(t) = ∑ⱼ ∫ u I j u t dμ j` (`freeInfected`), whose integrands are required to be
integrable for `t ∈ [0, T]`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Section 2,
equations (1)–(3). -/
structure IsSolution (μ : Fin 2 → Measure ℝ) (S I : Fin 2 → ℝ → ℝ → ℝ) : Prop where
  integrable : ∀ j, ∀ t ∈ Icc 0 M.T, Integrable (fun u => u * I j u t) (μ j)
  S_zero : ∀ j, ∀ u ∈ Icc M.um M.uM, S j u 0 = 1 - M.I₀
  I_zero : ∀ j, ∀ u ∈ Icc M.um M.uM, I j u 0 = M.I₀
  hasDerivWithinAt_S : ∀ j, ∀ u ∈ Icc M.um M.uM, ∀ t ∈ Icc 0 M.T,
    HasDerivWithinAt (S j u) (-(M.r * u * S j u t * freeInfected μ I t)) (Icc 0 M.T) t
  hasDerivWithinAt_I : ∀ j, ∀ u ∈ Icc M.um M.uM, ∀ t ∈ Icc 0 M.T,
    HasDerivWithinAt (I j u) (M.r * u * S j u t * freeInfected μ I t - M.α j * I j u t)
      (Icc 0 M.T) t

/-! ### Measures of the model -/

section Measures

variable {M} {ρ : Measure ℝ}

-- A measure vanishing off `[u_m, u_M]` is carried by `[u_m, u_M]`.
theorem ae_mem_Icc (h : ρ (Icc M.um M.uM)ᶜ = 0) : ∀ᵐ u ∂ρ, u ∈ Icc M.um M.uM := by
  rw [ae_iff]
  exact h

theorem ae_nonneg (h : ρ (Icc M.um M.uM)ᶜ = 0) : ∀ᵐ u ∂ρ, 0 ≤ u := by
  filter_upwards [ae_mem_Icc h] with u hu
  exact M.um_nonneg.trans hu.1

-- A function bounded on `[u_m, u_M]` and measurable is integrable for a finite measure
-- vanishing off `[u_m, u_M]`.
private theorem integrable_of_bound [IsFiniteMeasure ρ] (h : ρ (Icc M.um M.uM)ᶜ = 0) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f ρ) (C : ℝ) (hC : ∀ u ∈ Icc M.um M.uM, |f u| ≤ C) :
    Integrable f ρ := by
  refine Integrable.of_bound hf C ?_
  filter_upwards [ae_mem_Icc h] with u hu
  simpa [Real.norm_eq_abs] using hC u hu

theorem integrable_of_continuousOn [IsFiniteMeasure ρ] (h : ρ (Icc M.um M.uM)ᶜ = 0)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc M.um M.uM)) (hfm : Measurable f) :
    Integrable f ρ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact integrable_of_bound h hfm.aestronglyMeasurable C fun u hu => by
    simpa [Real.norm_eq_abs] using hC u hu

end Measures

/-! ### Exponential moments -/

section ExpMoment

variable {M} {ρ : Measure ℝ}

-- The exponential moment `∫ u ^ k e^{t u} dρ(u)`.
noncomputable def expMoment (ρ : Measure ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ u, u ^ k * Real.exp (t * u) ∂ρ

private theorem integrable_exp_mul [IsFiniteMeasure ρ] (h : ρ (Icc M.um M.uM)ᶜ = 0) (t : ℝ) :
    Integrable (fun u => Real.exp (t * u)) ρ :=
  integrable_of_continuousOn h (by fun_prop) (by fun_prop)

private theorem mem_interior_integrableExpSet [IsFiniteMeasure ρ] (h : ρ (Icc M.um M.uM)ᶜ = 0)
    (t : ℝ) : t ∈ interior (ProbabilityTheory.integrableExpSet id ρ) := by
  have : ProbabilityTheory.integrableExpSet id ρ = univ :=
    eq_univ_of_forall fun t => integrable_exp_mul h t
  simp [this]

theorem hasDerivAt_expMoment [IsFiniteMeasure ρ] (h : ρ (Icc M.um M.uM)ᶜ = 0) (k : ℕ)
    (t : ℝ) : HasDerivAt (expMoment ρ k) (expMoment ρ (k + 1) t) t := by
  have := ProbabilityTheory.hasDerivAt_integral_pow_mul_exp_real
    (mem_interior_integrableExpSet h t) k
  exact this

theorem continuous_expMoment [IsFiniteMeasure ρ] (h : ρ (Icc M.um M.uM)ᶜ = 0) (k : ℕ) :
    Continuous (expMoment ρ k) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_expMoment h k t).continuousAt

private theorem contDiff_one_expMoment [IsFiniteMeasure ρ] (h : ρ (Icc M.um M.uM)ᶜ = 0) (k : ℕ) :
    ContDiff ℝ 1 (expMoment ρ k) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_expMoment h k t).differentiableAt, ?_⟩
  have : deriv (expMoment ρ k) = expMoment ρ (k + 1) :=
    funext fun t => (hasDerivAt_expMoment h k t).deriv
  rw [this]
  exact continuous_expMoment h (k + 1)

private theorem expMoment_nonneg_of_even (h : ρ (Icc M.um M.uM)ᶜ = 0) {k : ℕ} (t : ℝ) :
    0 ≤ expMoment ρ k t := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_nonneg h] with u hu
  exact mul_nonneg (pow_nonneg hu k) (Real.exp_pos _).le

private theorem expMoment_le [IsFiniteMeasure ρ] (h : ρ (Icc M.um M.uM)ᶜ = 0) (k : ℕ) {t : ℝ}
    (ht : t ≤ 0) : expMoment ρ k t ≤ M.uM ^ k * ρ.real univ := by
  have hint : Integrable (fun _ : ℝ => M.uM ^ k) ρ := integrable_const _
  calc expMoment ρ k t ≤ ∫ _, M.uM ^ k ∂ρ := by
        refine integral_mono_ae (integrable_of_continuousOn h (by fun_prop) (by fun_prop)) hint ?_
        filter_upwards [ae_mem_Icc h] with u hu
        have hu0 : 0 ≤ u := M.um_nonneg.trans hu.1
        calc u ^ k * Real.exp (t * u) ≤ u ^ k * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hu0 k)
              exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg ht hu0)
          _ ≤ M.uM ^ k := by simpa using pow_le_pow_left₀ hu0 hu.2 k
    _ = M.uM ^ k * ρ.real univ := by simp [mul_comm]

end ExpMoment

/-! ### The reduced system -/

section Reduced

-- The coefficient `c = r (1 - I₀)` of the reduced system.
noncomputable def c : ℝ := M.r * (1 - M.I₀)

private theorem c_pos : 0 < M.c := mul_pos M.r_pos (by linarith [M.I₀_lt_one])

-- The field of the reduced system, `z' = w 0 + w 1` and
-- `w j' = c κ j z (w 0 + w 1) - α j w j`, with `z = y 0` and `w j = y j.succ`.
noncomputable def reducedField (κ : Fin 2 → ℝ → ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Fin.cons (y 1 + y 2) fun j => M.c * κ j (y 0) * (y 1 + y 2) - M.α j * y j.succ

@[simp] theorem reducedField_zero (κ : Fin 2 → ℝ → ℝ) (y : Fin 3 → ℝ) :
    M.reducedField κ y 0 = y 1 + y 2 := rfl

@[simp] theorem reducedField_succ (κ : Fin 2 → ℝ → ℝ) (y : Fin 3 → ℝ) (j : Fin 2) :
    M.reducedField κ y j.succ = M.c * κ j (y 0) * (y 1 + y 2) - M.α j * y j.succ := rfl

@[simp] theorem reducedField_one (κ : Fin 2 → ℝ → ℝ) (y : Fin 3 → ℝ) :
    M.reducedField κ y 1 = M.c * κ 0 (y 0) * (y 1 + y 2) - M.α 0 * y 1 := rfl

@[simp] theorem reducedField_two (κ : Fin 2 → ℝ → ℝ) (y : Fin 3 → ℝ) :
    M.reducedField κ y 2 = M.c * κ 1 (y 0) * (y 1 + y 2) - M.α 1 * y 2 := rfl

private theorem contDiff_reducedField {κ : Fin 2 → ℝ → ℝ} (hκ : ∀ j, ContDiff ℝ 1 (κ j)) :
    ContDiff ℝ 1 (M.reducedField κ) := by
  rw [contDiff_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [reducedField_zero]
    fun_prop
  · simp only [reducedField_succ]
    have := hκ j
    fun_prop

-- The bound `u_M² n j` on `κ j` over `[0, ∞)`.
noncomputable def kBound (j : Fin 2) : ℝ := M.uM ^ 2 * M.n j

-- The growth rate of the a priori bound on `w 0 + w 1`.
noncomputable def growth : ℝ := M.c * (M.kBound 0 + M.kBound 1) + |M.α 0| + |M.α 1|

-- The a priori bound on `w 0 + w 1` over `[0, T]`.
noncomputable def sBound : ℝ := M.I₀ * M.uM * (M.n 0 + M.n 1) * Real.exp (M.growth * M.T)

-- The a priori bound on `z` over `[0, T]`.
noncomputable def zBound : ℝ := M.T * M.sBound

private theorem uM_nonneg : 0 ≤ M.uM := M.um_nonneg.trans M.um_le_uM

private theorem kBound_nonneg (j : Fin 2) : 0 ≤ M.kBound j :=
  mul_nonneg (sq_nonneg _) (M.n_pos j).le

private theorem growth_nonneg : 0 ≤ M.growth := by
  unfold growth
  have := M.c_pos
  have := M.kBound_nonneg 0
  have := M.kBound_nonneg 1
  positivity

theorem sBound_nonneg : 0 ≤ M.sBound := by
  unfold sBound
  have := M.I₀_pos
  have := M.uM_nonneg
  have := M.n_pos 0
  have := M.n_pos 1
  positivity

theorem zBound_nonneg : 0 ≤ M.zBound := mul_nonneg M.T_nonneg M.sBound_nonneg

-- Existence for the reduced system with nonnegative coefficients `κ j` bounded by
-- `kBound j` on `[0, ∞)`: a solution on `[0, T]` that stays nonnegative and within the a priori
-- bounds.
private theorem exists_reduced_solution {κ : Fin 2 → ℝ → ℝ} (hκ : ∀ j, ContDiff ℝ 1 (κ j))
    (hκ0 : ∀ j x, 0 ≤ κ j x) (hκK : ∀ j x, 0 ≤ x → κ j x ≤ M.kBound j)
    {x₀ : Fin 3 → ℝ} (hz : x₀ 0 = 0) (hw : ∀ i, 0 ≤ x₀ i)
    (hs : x₀ 1 + x₀ 2 ≤ M.I₀ * M.uM * (M.n 0 + M.n 1)) :
    ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧ Continuous x ∧
      ∀ t ∈ Icc 0 M.T, HasDerivAt x (M.reducedField κ (x t)) t ∧ (∀ i, 0 ≤ x t i) ∧
        x t 1 + x t 2 ≤ M.sBound ∧ x t 0 ≤ M.zBound := by
  set F := M.reducedField κ with hFdef
  let lo : Fin 3 → ℝ := fun _ => -1
  let hi : Fin 3 → ℝ := Fin.cons (M.zBound + 1) fun _ => M.sBound + 1
  have hlohi : lo ≤ hi := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [lo, hi]; linarith [M.zBound_nonneg]
    · simp [lo, hi]; linarith [M.sBound_nonneg]
  let p : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y i => projIcc (lo i) (hi i) (hlohi i) (y i)
  have hp (y : Fin 3 → ℝ) : p y ∈ Icc lo hi :=
    ⟨fun i => (projIcc (lo i) (hi i) (hlohi i) (y i)).property.1,
      fun i => (projIcc (lo i) (hi i) (hlohi i) (y i)).property.2⟩
  have hpeq {y : Fin 3 → ℝ} (hy : y ∈ Icc lo hi) : p y = y := by
    funext i
    simp [p, projIcc_of_mem _ ⟨hy.1 i, hy.2 i⟩]
  have hplip : LipschitzWith 1 p := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro i
    calc dist (p x i) (p y i) ≤ dist (x i) (y i) := by
          simpa [p, Subtype.dist_eq] using
            (LipschitzWith.projIcc (hlohi i)).dist_le_mul (x i) (y i)
      _ ≤ dist x y := dist_le_pi_dist x y i
  have hFl : LocallyLipschitz F := (M.contDiff_reducedField hκ).locallyLipschitz
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc lo hi)) hFl.locallyLipschitzOn
  have hFp : LipschitzWith K (F ∘ p) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc dist (F (p x)) (F (p y)) ≤ K * dist (p x) (p y) := hK.dist_le_mul _ (hp x) _ (hp y)
      _ ≤ K * dist x y := by
          gcongr
          simpa using hplip.dist_le_mul x y
  obtain ⟨x, ⟨hx0, hxd⟩, -⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ => F ∘ p) 0 x₀ K (hFp.continuous.comp continuous_snd) fun _ => hFp
  -- the clamped solution stays in the nonnegative orthant
  have hhi : ∀ i, (0 : ℝ) ≤ hi i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hi]; linarith [M.zBound_nonneg]
    · simp [hi]; linarith [M.sBound_nonneg]
  have hpnn {y : Fin 3 → ℝ} (hy : ∀ i, 0 ≤ y i) (i : Fin 3) : 0 ≤ p y i ∧ p y i ≤ y i := by
    simp only [p, coe_projIcc]
    constructor
    · exact le_max_of_le_right (le_min (hhi i) (hy i))
    · exact max_le (by simp only [lo]; linarith [hy i]) (min_le_right _ _)
  have hbd : ∀ y : Fin 3 → ℝ, (∀ s, 0 ≤ y s) → ∀ i, y i = 0 → 0 ≤ (F ∘ p) y i := by
    intro y hy i hi0
    have hq := fun k => hpnn hy k
    have hqi : p y i = 0 := le_antisymm ((hq i).2.trans hi0.le) (hq i).1
    simp only [Function.comp_apply, hFdef]
    induction i using Fin.cases with
    | zero => simp only [reducedField_zero]; linarith [(hq 1).1, (hq 2).1]
    | succ j =>
      simp only [reducedField_succ, hqi, mul_zero, sub_zero]
      exact mul_nonneg (mul_nonneg M.c_pos.le (hκ0 j _)) (add_nonneg (hq 1).1 (hq 2).1)
  have hpos : ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i := by
    intro t ht
    exact MetaMathlibExt.orthant_invariant_of_boundary_nonneg hFp.locallyLipschitz hbd
      (convex_Ici 0) (fun t _ => hxd t) (Set.mem_Ici.2 le_rfl) (by rw [hx0]; exact hw) t ht ht
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hxd t).continuousAt
  have hcoord : ∀ t (i : Fin 3), HasDerivAt (fun t => x t i) ((F ∘ p) (x t) i) t :=
    fun t i => hasDerivAt_pi.1 (hxd t) i
  set S0 := M.I₀ * M.uM * (M.n 0 + M.n 1) with hS0
  have hS0nn : 0 ≤ S0 := by
    have := M.I₀_pos; have := M.uM_nonneg; have := M.n_pos 0; have := M.n_pos 1
    positivity
  -- the a priori bound on `w 0 + w 1`
  have hsb : ∀ t ∈ Icc 0 M.T, x t 1 + x t 2 ≤ M.sBound := by
    have hf : ContinuousOn (fun t => x t 1 + x t 2) (Icc 0 M.T) :=
      (((continuous_apply 1).comp hxc).add ((continuous_apply 2).comp hxc)).continuousOn
    have key := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun t => x t 1 + x t 2) (f' := fun t => (F ∘ p) (x t) 1 + (F ∘ p) (x t) 2)
      (δ := S0) (K := M.growth) (ε := 0) (a := 0) (b := M.T) hf
      (fun t _ => ((hcoord t 1).add (hcoord t 2)).hasDerivWithinAt) ?_ ?_
    · intro t ht
      have h1 := key t ht
      have hnn : 0 ≤ x t 1 + x t 2 := add_nonneg (hpos t ht.1 1) (hpos t ht.1 2)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, gronwallBound_ε0, sub_zero] at h1
      calc x t 1 + x t 2 ≤ S0 * Real.exp (M.growth * t) := h1
        _ ≤ S0 * Real.exp (M.growth * M.T) :=
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 M.growth_nonneg)) hS0nn
        _ = M.sBound := by simp [S0, sBound]
    · rw [hx0, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (hw 1) (hw 2))]
      exact hs
    · intro t ht
      have hx := fun k => hpos t ht.1 k
      set q := p (x t) with hqdef
      have hq := fun k => hpnn hx k
      have hk0 := hκK 0 (q 0) (hq 0).1
      have hk1 := hκK 1 (q 0) (hq 0).1
      have hq12 : q 1 + q 2 ≤ x t 1 + x t 2 := add_le_add (hq 1).2 (hq 2).2
      have hq12nn : 0 ≤ q 1 + q 2 := add_nonneg (hq 1).1 (hq 2).1
      have e1 : 0 ≤ M.c * κ 0 (q 0) * (q 1 + q 2) :=
        mul_nonneg (mul_nonneg M.c_pos.le (hκ0 0 _)) hq12nn
      have e2 : 0 ≤ M.c * κ 1 (q 0) * (q 1 + q 2) :=
        mul_nonneg (mul_nonneg M.c_pos.le (hκ0 1 _)) hq12nn
      have e1' : M.c * κ 0 (q 0) * (q 1 + q 2) ≤ M.c * M.kBound 0 * (x t 1 + x t 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hk0 M.c_pos.le) hq12 hq12nn
          (mul_nonneg M.c_pos.le (M.kBound_nonneg 0))
      have e2' : M.c * κ 1 (q 0) * (q 1 + q 2) ≤ M.c * M.kBound 1 * (x t 1 + x t 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hk1 M.c_pos.le) hq12 hq12nn
          (mul_nonneg M.c_pos.le (M.kBound_nonneg 1))
      have e3 : |M.α 0 * q 1| ≤ |M.α 0| * x t 1 := by
        rw [abs_mul, abs_of_nonneg (hq 1).1]
        exact mul_le_mul_of_nonneg_left (hq 1).2 (abs_nonneg _)
      have e4 : |M.α 1 * q 2| ≤ |M.α 1| * x t 2 := by
        rw [abs_mul, abs_of_nonneg (hq 2).1]
        exact mul_le_mul_of_nonneg_left (hq 2).2 (abs_nonneg _)
      have hid : M.growth * (x t 1 + x t 2) = M.c * M.kBound 0 * (x t 1 + x t 2) +
          M.c * M.kBound 1 * (x t 1 + x t 2) + |M.α 0| * x t 1 + |M.α 0| * x t 2 +
          |M.α 1| * x t 1 + |M.α 1| * x t 2 := by unfold growth; ring
      have f1 : 0 ≤ |M.α 0| * x t 2 := mul_nonneg (abs_nonneg _) (hx 2)
      have f2 : 0 ≤ |M.α 1| * x t 1 := mul_nonneg (abs_nonneg _) (hx 1)
      have hnn : 0 ≤ x t 1 + x t 2 := add_nonneg (hx 1) (hx 2)
      simp only [Function.comp_apply, hFdef, reducedField_one, reducedField_two]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, add_zero, hid]
      rw [abs_le]
      constructor <;> linarith [abs_le.1 e3, abs_le.1 e4]
  -- the a priori bound on `z`
  have hzb : ∀ t ∈ Icc 0 M.T, x t 0 ≤ M.zBound := by
    have hf : ContinuousOn (fun t => x t 0) (Icc 0 M.T) :=
      ((continuous_apply 0).comp hxc).continuousOn
    have key := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun t => x t 0) (f' := fun t => (F ∘ p) (x t) 0)
      (δ := 0) (K := 0) (ε := M.sBound) (a := 0) (b := M.T) hf
      (fun t _ => (hcoord t 0).hasDerivWithinAt) ?_ ?_
    · intro t ht
      have h1 := key t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (hpos t ht.1 0), gronwallBound_K0, sub_zero] at h1
      have h2 : x t 0 ≤ M.sBound * t := by simpa using h1
      calc x t 0 ≤ M.sBound * t := h2
        _ ≤ M.sBound * M.T := mul_le_mul_of_nonneg_left ht.2 M.sBound_nonneg
        _ = M.zBound := by simp [zBound, mul_comm]
    · rw [hx0, hz, norm_zero]
    · intro t ht
      have hx := fun k => hpos t ht.1 k
      have hq := fun k => hpnn hx k
      simp only [Function.comp_apply, hFdef, reducedField_zero, zero_mul, zero_add]
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (hq 1).1 (hq 2).1)]
      linarith [(hq 1).2, (hq 2).2, hsb t ⟨ht.1, ht.2.le⟩]
  refine ⟨x, hx0, hxc, fun t ht => ?_⟩
  have hx := fun k => hpos t ht.1 k
  have hbox : x t ∈ Icc lo hi := by
    constructor
    · intro i; simp only [lo]; linarith [hx i]
    · intro i
      induction i using Fin.cases with
      | zero => simp only [hi, Fin.cons_zero]; linarith [hzb t ht]
      | succ j =>
        simp only [hi, Fin.cons_succ]
        have := hsb t ht
        fin_cases j <;> simp <;> linarith [hx 1, hx 2]
  refine ⟨?_, hx, hsb t ht, hzb t ht⟩
  have := hxd t
  rwa [Function.comp_apply, hpeq hbox] at this


-- Uniqueness for the reduced system on `[0, b]`, for continuously differentiable `κ j`.
private theorem reduced_unique {κ : Fin 2 → ℝ → ℝ} (hκ : ∀ j, ContDiff ℝ 1 (κ j))
    {x y : ℝ → Fin 3 → ℝ} {b : ℝ} (hx : ContinuousOn x (Icc 0 b))
    (hx' : ∀ t ∈ Ico 0 b, HasDerivWithinAt x (M.reducedField κ (x t)) (Ici t) t)
    (hy : ContinuousOn y (Icc 0 b))
    (hy' : ∀ t ∈ Ico 0 b, HasDerivWithinAt y (M.reducedField κ (y t)) (Ici t) t)
    (h0 : x 0 = y 0) : EqOn x y (Icc 0 b) := by
  let S := x '' Icc 0 b ∪ y '' Icc 0 b
  have hS : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn hx).union (isCompact_Icc.image_of_continuousOn hy)
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
    (M.contDiff_reducedField hκ).locallyLipschitz.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => M.reducedField κ) (s := fun _ => S)
    (fun _ _ => hL) hx hx' (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩) hy hy'
    (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) h0

end Reduced

/-! ### The reduced system of an action distribution -/

section ReducedMeasures

variable {μ : Fin 2 → Measure ℝ}

-- The coefficient `κ(x) = ∫ u² e^{-r x u} dρ(u)` of the reduced system.
noncomputable def kappa (ρ : Measure ℝ) (x : ℝ) : ℝ := expMoment ρ 2 (-(M.r * x))

-- The function `L(x) = ∫ u e^{-r x u} dρ(u)`, with `L' = -r κ`.
private noncomputable def lam (ρ : Measure ℝ) (x : ℝ) : ℝ := expMoment ρ 1 (-(M.r * x))

-- The initial point `(0, I₀ ∫ u dμ 0, I₀ ∫ u dμ 1)` of the reduced system.
noncomputable def reducedInit (μ : Fin 2 → Measure ℝ) : Fin 3 → ℝ :=
  Fin.cons 0 fun j => M.I₀ * ∫ u, u ∂μ j

@[simp] theorem reducedInit_zero : M.reducedInit μ 0 = 0 := rfl

@[simp] theorem reducedInit_succ (j : Fin 2) : M.reducedInit μ j.succ = M.I₀ * ∫ u, u ∂μ j :=
  rfl

variable {M}

theorem IsActionDistribution.isFiniteMeasure (hμ : M.IsActionDistribution μ) (j : Fin 2) :
    IsFiniteMeasure (μ j) :=
  ⟨by rw [(hμ j).1]; exact ENNReal.ofReal_lt_top⟩

theorem IsActionDistribution.real_univ (hμ : M.IsActionDistribution μ) (j : Fin 2) :
    (μ j).real univ = M.n j := by
  simp [Measure.real, (hμ j).1, (M.n_pos j).le]

theorem IsActionDistribution.integral_id_nonneg (hμ : M.IsActionDistribution μ) (j : Fin 2) :
    0 ≤ ∫ u, u ∂μ j :=
  integral_nonneg_of_ae (ae_nonneg (hμ j).2)

private theorem IsActionDistribution.integral_id_le (hμ : M.IsActionDistribution μ) (j : Fin 2) :
    ∫ u, u ∂μ j ≤ M.uM * M.n j := by
  have := hμ.isFiniteMeasure j
  calc ∫ u, u ∂μ j ≤ ∫ _, M.uM ∂μ j := by
        refine integral_mono_ae (integrable_of_continuousOn (hμ j).2 continuousOn_id
          measurable_id) (integrable_const _) ?_
        filter_upwards [ae_mem_Icc (hμ j).2] with u hu using hu.2
    _ = M.uM * M.n j := by rw [integral_const, smul_eq_mul, hμ.real_univ, mul_comm]

theorem contDiff_kappa {ρ : Measure ℝ} [IsFiniteMeasure ρ] (h : ρ (Icc M.um M.uM)ᶜ = 0) :
    ContDiff ℝ 1 (M.kappa ρ) :=
  (contDiff_one_expMoment h 2).comp (by fun_prop)

private theorem kappa_nonneg {ρ : Measure ℝ} (h : ρ (Icc M.um M.uM)ᶜ = 0) (x : ℝ) :
    0 ≤ M.kappa ρ x :=
  expMoment_nonneg_of_even h _

private theorem IsActionDistribution.kappa_le (hμ : M.IsActionDistribution μ) (j : Fin 2) {x : ℝ}
    (hx : 0 ≤ x) : M.kappa (μ j) x ≤ M.kBound j := by
  have := hμ.isFiniteMeasure j
  have := expMoment_le (hμ j).2 2 (t := -(M.r * x)) (by nlinarith [M.r_pos])
  rwa [hμ.real_univ] at this

private theorem hasDerivAt_lam {ρ : Measure ℝ} [IsFiniteMeasure ρ] (h : ρ (Icc M.um M.uM)ᶜ = 0)
    (x : ℝ) : HasDerivAt (M.lam ρ) (-(M.r * M.kappa ρ x)) x := by
  have h2 : HasDerivAt (fun y => -(M.r * y)) (-M.r) x := by
    have := hasDerivAt_mul_const (-M.r) (x := x)
    convert this using 1
    funext y
    ring
  have h1 := (hasDerivAt_expMoment h 1 (-(M.r * x))).comp x h2
  have : (expMoment ρ 1 ∘ fun y => -(M.r * y)) = M.lam ρ := rfl
  rw [this] at h1
  convert h1 using 1
  simp only [kappa, Nat.reduceAdd]
  ring

private theorem continuous_lam {ρ : Measure ℝ} [IsFiniteMeasure ρ] (h : ρ (Icc M.um M.uM)ᶜ = 0) :
    Continuous (M.lam ρ) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_lam h x).continuousAt

-- The reduced system of an action distribution has a solution on `[0, T]`, nonnegative and
-- within the a priori bounds.
theorem exists_reducedSolution (hμ : M.IsActionDistribution μ) :
    ∃ x : ℝ → Fin 3 → ℝ, x 0 = M.reducedInit μ ∧ Continuous x ∧
      ∀ t ∈ Icc 0 M.T, HasDerivAt x (M.reducedField (fun j => M.kappa (μ j)) (x t)) t ∧
        (∀ i, 0 ≤ x t i) ∧ x t 1 + x t 2 ≤ M.sBound ∧ x t 0 ≤ M.zBound := by
  have hfin := hμ.isFiniteMeasure
  refine M.exists_reduced_solution (fun j => contDiff_kappa (hμ j).2)
    (fun j => kappa_nonneg (hμ j).2) (fun j x hx => hμ.kappa_le j hx) rfl ?_ ?_
  · intro i
    induction i using Fin.cases with
    | zero => simp
    | succ j => exact mul_nonneg M.I₀_pos.le (hμ.integral_id_nonneg j)
  · have h0 := hμ.integral_id_le 0
    have h1 := hμ.integral_id_le 1
    have hI := M.I₀_pos
    change M.I₀ * ∫ u, u ∂μ 0 + M.I₀ * ∫ u, u ∂μ 1 ≤ M.I₀ * M.uM * (M.n 0 + M.n 1)
    nlinarith

end ReducedMeasures

/-! ### The agents' probabilities given the cumulative infection pressure -/

private theorem hasDerivAt_neg_mul (a x : ℝ) : HasDerivAt (fun t => -(a * t)) (-a) x := by
  have := hasDerivAt_mul_const (-a) (x := x)
  convert this using 1
  funext y
  ring

section Agents

variable {ρ : Measure ℝ}

-- The susceptible probability `(1 - I₀) e^{-r u H(t)}` of an agent playing `u`, given the
-- cumulative free infected density `H`.
private noncomputable def agentS (H : ℝ → ℝ) (u t : ℝ) : ℝ :=
  (1 - M.I₀) * Real.exp (-(M.r * u * H t))

-- The infected probability `e^{-α t} (1 + α ∫₀ᵗ e^{α τ} S(τ) dτ) - S(t)` of an agent of type
-- `j` playing `u`, given the cumulative free infected density `H`.
private noncomputable def agentI (j : Fin 2) (H : ℝ → ℝ) (u t : ℝ) : ℝ :=
  Real.exp (-(M.α j * t)) * (1 + M.α j * ∫ τ in (0)..t, Real.exp (M.α j * τ) * M.agentS H u τ) -
    M.agentS H u t

private theorem continuous_agentS {H : ℝ → ℝ} (hH : Continuous H) :
    Continuous (Function.uncurry (M.agentS H)) := by
  unfold agentS
  fun_prop

private theorem continuous_agentI {H : ℝ → ℝ} (hH : Continuous H) (j : Fin 2) :
    Continuous (Function.uncurry (M.agentI j H)) := by
  have hS := M.continuous_agentS hH
  have hint : Continuous fun p : ℝ × ℝ =>
      ∫ τ in (0)..p.2, Real.exp (M.α j * τ) * M.agentS H p.1 τ := by
    have hg : Continuous (Function.uncurry fun u τ => Real.exp (M.α j * τ) * M.agentS H u τ) := by
      have : Continuous fun q : ℝ × ℝ => M.agentS H q.1 q.2 := hS
      change Continuous fun q : ℝ × ℝ => Real.exp (M.α j * q.2) * M.agentS H q.1 q.2
      fun_prop
    exact intervalIntegral.continuous_parametric_primitive_of_continuous hg
  unfold agentI
  have : Continuous fun q : ℝ × ℝ => M.agentS H q.1 q.2 := hS
  change Continuous fun p : ℝ × ℝ => Real.exp (-(M.α j * p.2)) *
    (1 + M.α j * ∫ τ in (0)..p.2, Real.exp (M.α j * τ) * M.agentS H p.1 τ) - M.agentS H p.1 p.2
  fun_prop


private theorem hasDerivWithinAt_agentS {H : ℝ → ℝ} {h : ℝ} {s : Set ℝ} {t : ℝ}
    (hH : HasDerivWithinAt H h s t) (u : ℝ) :
    HasDerivWithinAt (M.agentS H u) (-(M.r * u * M.agentS H u t * h)) s t := by
  have h1 : HasDerivWithinAt (fun τ => -(M.r * u * H τ)) (-(M.r * u * h)) s t :=
    (hH.const_mul (M.r * u)).neg
  have h2 := h1.exp.const_mul (1 - M.I₀)
  refine h2.congr_deriv ?_
  rw [show M.agentS H u t = (1 - M.I₀) * Real.exp (-(M.r * u * H t)) from rfl]
  ring

private theorem hasDerivWithinAt_agentI {H : ℝ → ℝ} (hHc : Continuous H) {h : ℝ} {s : Set ℝ} {t : ℝ}
    (hH : HasDerivWithinAt H h s t) (j : Fin 2) (u : ℝ) :
    HasDerivWithinAt (M.agentI j H u)
      (M.r * u * M.agentS H u t * h - M.α j * M.agentI j H u t) s t := by
  have hSu : Continuous fun τ => M.agentS H u τ :=
    (M.continuous_agentS hHc).comp (continuous_const.prodMk continuous_id)
  have hSc : Continuous fun τ => Real.exp (M.α j * τ) * M.agentS H u τ :=
    (by fun_prop : Continuous fun τ : ℝ => Real.exp (M.α j * τ)).mul hSu
  have hQ : HasDerivWithinAt (fun t => ∫ τ in (0)..t, Real.exp (M.α j * τ) * M.agentS H u τ)
      (Real.exp (M.α j * t) * M.agentS H u t) s t :=
    (hSc.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt
  have hE : HasDerivWithinAt (fun t => Real.exp (-(M.α j * t)))
      (Real.exp (-(M.α j * t)) * (-(M.α j))) s t :=
    (hasDerivAt_neg_mul (M.α j) t).hasDerivWithinAt.exp
  have h3 := (hE.mul ((hQ.const_mul (M.α j)).const_add 1)).sub (M.hasDerivWithinAt_agentS hH u)
  refine h3.congr_deriv ?_
  have hexp : Real.exp (-(M.α j * t)) * Real.exp (M.α j * t) = 1 := by
    rw [← Real.exp_add]; simp
  rw [show M.agentI j H u t = Real.exp (-(M.α j * t)) * (1 + M.α j *
    ∫ τ in (0)..t, Real.exp (M.α j * τ) * M.agentS H u τ) - M.agentS H u t from rfl]
  linear_combination (M.α j * M.agentS H u t) * hexp

private theorem integral_mul_agentS (ρ : Measure ℝ) (H : ℝ → ℝ) (τ : ℝ) :
    ∫ u, u * M.agentS H u τ ∂ρ = (1 - M.I₀) * M.lam ρ (H τ) := by
  simp only [agentS, lam, expMoment]
  rw [← integral_const_mul]
  congr 1
  funext u
  ring_nf

-- The infected activity mass `∫ u I j u t dρ(u)` of agents of type `j` with action
-- distribution `ρ`, given the cumulative free infected density `H`.
private noncomputable def infectedMass (ρ : Measure ℝ) (j : Fin 2) (H : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u, u * M.agentI j H u t ∂ρ

private theorem infectedMass_eq [IsFiniteMeasure ρ] (h : ρ (Icc M.um M.uM)ᶜ = 0) {H : ℝ → ℝ}
    (hHc : Continuous H) (j : Fin 2) (t : ℝ) :
    M.infectedMass ρ j H t = Real.exp (-(M.α j * t)) * ((∫ u, u ∂ρ) +
      M.α j * (1 - M.I₀) * ∫ τ in (0)..t, Real.exp (M.α j * τ) * M.lam ρ (H τ)) -
      (1 - M.I₀) * M.lam ρ (H t) := by
  have hS := M.continuous_agentS hHc
  have hpt : (fun u => u * M.agentI j H u t) = fun u => Real.exp (-(M.α j * t)) * u +
      Real.exp (-(M.α j * t)) * M.α j *
        (∫ τ in (0)..t, Real.exp (M.α j * τ) * (u * M.agentS H u τ)) -
      u * M.agentS H u t := by
    funext u
    have : ∫ τ in (0)..t, Real.exp (M.α j * τ) * (u * M.agentS H u τ) =
        u * ∫ τ in (0)..t, Real.exp (M.α j * τ) * M.agentS H u τ := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext τ
      ring
    rw [this]
    simp only [agentI]
    ring
  have hg : Continuous (Function.uncurry fun u τ =>
      Real.exp (M.α j * τ) * (u * M.agentS H u τ)) := by
    change Continuous fun q : ℝ × ℝ => Real.exp (M.α j * q.2) * (q.1 * M.agentS H q.1 q.2)
    have : Continuous fun q : ℝ × ℝ => M.agentS H q.1 q.2 := hS
    fun_prop
  have hint1 : Integrable (fun u : ℝ => Real.exp (-(M.α j * t)) * u) ρ :=
    integrable_of_continuousOn h (by fun_prop) (by fun_prop)
  have hcont2 : Continuous fun u => ∫ τ in (0)..t, Real.exp (M.α j * τ) * (u * M.agentS H u τ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 t
  have hint2 : Integrable (fun u => Real.exp (-(M.α j * t)) * M.α j *
      (∫ τ in (0)..t, Real.exp (M.α j * τ) * (u * M.agentS H u τ))) ρ :=
    integrable_of_continuousOn h (hcont2.const_mul _).continuousOn (hcont2.const_mul _).measurable
  have hcont3 : Continuous fun u => u * M.agentS H u t :=
    continuous_id.mul (hS.comp (continuous_id.prodMk continuous_const))
  have hint3 : Integrable (fun u => u * M.agentS H u t) ρ :=
    integrable_of_continuousOn h hcont3.continuousOn hcont3.measurable
  have hint12 : Integrable (fun u => Real.exp (-(M.α j * t)) * u + Real.exp (-(M.α j * t)) *
      M.α j * (∫ τ in (0)..t, Real.exp (M.α j * τ) * (u * M.agentS H u τ))) ρ := hint1.add hint2
  rw [infectedMass, hpt, integral_sub hint12 hint3, integral_add hint1 hint2,
    integral_const_mul, integral_const_mul,
    integral_intervalIntegral_swap_of_continuous isCompact_Icc h hg 0 t,
    integral_mul_agentS]
  have : ∫ τ in (0)..t, ∫ u, Real.exp (M.α j * τ) * (u * M.agentS H u τ) ∂ρ =
      (1 - M.I₀) * ∫ τ in (0)..t, Real.exp (M.α j * τ) * M.lam ρ (H τ) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext τ
    rw [integral_const_mul, integral_mul_agentS]
    ring
  rw [this]
  ring

private theorem hasDerivWithinAt_infectedMass [IsFiniteMeasure ρ] (h : ρ (Icc M.um M.uM)ᶜ = 0)
    {H : ℝ → ℝ} (hHc : Continuous H) (j : Fin 2) {b : ℝ} {t : ℝ} (ht : t ∈ Icc 0 b) {hd : ℝ}
    (hH : HasDerivWithinAt H hd (Icc 0 b) t) :
    HasDerivWithinAt (M.infectedMass ρ j H)
      (M.c * M.kappa ρ (H t) * hd - M.α j * M.infectedMass ρ j H t) (Icc 0 b) t := by
  set m := ∫ u, u ∂ρ
  set f : ℝ → ℝ := fun t => Real.exp (-(M.α j * t)) * (m +
      M.α j * (1 - M.I₀) * ∫ τ in (0)..t, Real.exp (M.α j * τ) * M.lam ρ (H τ)) -
      (1 - M.I₀) * M.lam ρ (H t) with hf
  have hEq : EqOn (M.infectedMass ρ j H) f (Icc 0 b) := fun t' _ =>
    M.infectedMass_eq h hHc j t'
  have hLc : Continuous fun τ => Real.exp (M.α j * τ) * M.lam ρ (H τ) :=
    (by fun_prop : Continuous fun τ : ℝ => Real.exp (M.α j * τ)).mul
      ((continuous_lam h).comp hHc)
  have hQ : HasDerivWithinAt (fun t => ∫ τ in (0)..t, Real.exp (M.α j * τ) * M.lam ρ (H τ))
      (Real.exp (M.α j * t) * M.lam ρ (H t)) (Icc 0 b) t :=
    (hLc.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt
  have hE : HasDerivWithinAt (fun t => Real.exp (-(M.α j * t)))
      (Real.exp (-(M.α j * t)) * (-(M.α j))) (Icc 0 b) t :=
    (hasDerivAt_neg_mul (M.α j) t).hasDerivWithinAt.exp
  have hL : HasDerivWithinAt (fun t => M.lam ρ (H t)) (-(M.r * M.kappa ρ (H t)) * hd)
      (Icc 0 b) t :=
    (hasDerivAt_lam h (H t)).comp_hasDerivWithinAt t hH
  have hfd := (hE.mul ((hQ.const_mul (M.α j * (1 - M.I₀))).const_add m)).sub
    (hL.const_mul (1 - M.I₀))
  have hfd' : HasDerivWithinAt f (M.c * M.kappa ρ (H t) * hd - M.α j * f t) (Icc 0 b) t := by
    convert hfd using 1
    have hexp : Real.exp (-(M.α j * t)) * Real.exp (M.α j * t) = 1 := by
      rw [← Real.exp_add]; simp
    simp only [hf, c]
    linear_combination (-(M.α j * (1 - M.I₀) * M.lam ρ (H t))) * hexp
  rw [hEq ht]
  exact hfd'.congr (fun t' ht' => hEq ht') (hEq ht)


end Agents

private theorem hasDerivAt_exp_mul (a x : ℝ) :
    HasDerivAt (fun t => Real.exp (a * t)) (Real.exp (a * x) * a) x := by
  have := (hasDerivAt_mul_const a (x := x)).exp
  convert this using 1
  · funext y; rw [mul_comm]
  · rw [mul_comm a x]

section Existence

variable {μ : Fin 2 → Measure ℝ}

-- The agents' probabilities built from a solution of the reduced system solve the original
-- system, whose free infected density is then `w 0 + w 1`.
private theorem isSolution_of_reduced (hμ : M.IsActionDistribution μ) {x : ℝ → Fin 3 → ℝ}
    (hx0 : x 0 = M.reducedInit μ) (hxc : Continuous x)
    (hx : ∀ t ∈ Icc 0 M.T, HasDerivAt x (M.reducedField (fun j => M.kappa (μ j)) (x t)) t) :
    M.IsSolution μ (fun _ => M.agentS fun t => x t 0) (fun j => M.agentI j fun t => x t 0) ∧
      ∀ t ∈ Icc 0 M.T,
        freeInfected μ (fun j => M.agentI j fun t => x t 0) t = x t 1 + x t 2 := by
  have hfin := hμ.isFiniteMeasure
  set z : ℝ → ℝ := fun t => x t 0 with hzdef
  have hzc : Continuous z := (continuous_apply 0).comp hxc
  have hz00 : z 0 = 0 := by simp [hzdef, hx0]
  have hcoord : ∀ t ∈ Icc 0 M.T, ∀ i : Fin 3, HasDerivWithinAt (fun t => x t i)
      (M.reducedField (fun j => M.kappa (μ j)) (x t) i) (Icc 0 M.T) t :=
    fun t ht i => (hasDerivAt_pi.1 (hx t ht) i).hasDerivWithinAt
  have hz : ∀ t ∈ Icc 0 M.T, HasDerivWithinAt z (x t 1 + x t 2) (Icc 0 M.T) t := fun t ht => by
    simpa using hcoord t ht 0
  have hmass : ∀ j : Fin 2, ∀ t ∈ Icc 0 M.T, M.infectedMass (μ j) j z t = x t j.succ := by
    intro j
    refine MathlibExt.Analysis.ODE.eqOn_Icc_of_hasDerivWithinAt_linear
      (k := fun t => M.c * M.kappa (μ j) (z t) * (x t 1 + x t 2)) (c := fun _ => M.α j)
      (A := fun t => M.α j * t)
      (fun t _ => by simpa using ((hasDerivAt_id t).const_mul (M.α j)).hasDerivWithinAt)
      (fun t ht => M.hasDerivWithinAt_infectedMass (hμ j).2 hzc j ht (hz t ht))
      (fun t ht => by simpa using hcoord t ht j.succ) ?_
    have hI0 : ∀ u, M.agentI j z u 0 = M.I₀ := by
      intro u
      simp [agentI, agentS, hz00]
    simp only [infectedMass, hI0, hx0, reducedInit_succ]
    rw [integral_mul_const, mul_comm]
  have hfree : ∀ t ∈ Icc 0 M.T,
      freeInfected μ (fun j => M.agentI j z) t = x t 1 + x t 2 := by
    intro t ht
    have h0 := hmass 0 t ht
    have h1 := hmass 1 t ht
    simp only [infectedMass] at h0 h1
    simp only [freeInfected, Fin.sum_univ_two, h0, h1]
    rfl
  refine ⟨⟨fun j t ht => ?_, fun j u _ => ?_, fun j u _ => ?_, fun j u _ t ht => ?_,
    fun j u _ t ht => ?_⟩, hfree⟩
  · have hcont : Continuous fun u => u * M.agentI j z u t :=
      continuous_id.mul ((M.continuous_agentI hzc j).comp (continuous_id.prodMk continuous_const))
    exact integrable_of_continuousOn (hμ j).2 hcont.continuousOn hcont.measurable
  · simp [agentS, hz00]
  · simp [agentI, agentS, hz00]
  · rw [hfree t ht]
    exact M.hasDerivWithinAt_agentS (hz t ht) u
  · rw [hfree t ht]
    exact M.hasDerivWithinAt_agentI hzc (hz t ht) j u

end Existence

section Uniqueness

variable {μ : Fin 2 → Measure ℝ} {S I : Fin 2 → ℝ → ℝ → ℝ}

-- Given a cumulative free infected density `H` of a solution on `[0, b]`, every agent's
-- probabilities are the explicit ones.
private theorem eq_agent_of_cumulative (hsol : M.IsSolution μ S I) {b : ℝ} (hbT : b ≤ M.T)
    {H : ℝ → ℝ} (hHc : Continuous H) (hH0 : H 0 = 0)
    (hH : ∀ t ∈ Icc 0 b, HasDerivWithinAt H (freeInfected μ I t) (Icc 0 b) t)
    (j : Fin 2) {u : ℝ} (hu : u ∈ Icc M.um M.uM) :
    ∀ t ∈ Icc 0 b, S j u t = M.agentS H u t ∧ I j u t = M.agentI j H u t := by
  have hsub : Icc 0 b ⊆ Icc 0 M.T := Icc_subset_Icc_right hbT
  have hS : EqOn (S j u) (M.agentS H u) (Icc 0 b) := by
    refine MathlibExt.Analysis.ODE.eqOn_Icc_of_hasDerivWithinAt_linear (k := fun _ => 0)
      (c := fun t => M.r * u * freeInfected μ I t) (A := fun t => M.r * u * H t)
      (fun t ht => (hH t ht).const_mul (M.r * u)) (fun t ht => ?_) (fun t ht => ?_) ?_
    · exact ((hsol.hasDerivWithinAt_S j u hu t (hsub ht)).mono hsub).congr_deriv (by ring)
    · exact (M.hasDerivWithinAt_agentS (hH t ht) u).congr_deriv (by ring)
    · rw [hsol.S_zero j u hu]
      simp [agentS, hH0]
  have hI : EqOn (I j u) (M.agentI j H u) (Icc 0 b) := by
    refine MathlibExt.Analysis.ODE.eqOn_Icc_of_hasDerivWithinAt_linear
      (k := fun t => M.r * u * M.agentS H u t * freeInfected μ I t) (c := fun _ => M.α j)
      (A := fun t => M.α j * t)
      (fun t _ => by simpa using ((hasDerivAt_id t).const_mul (M.α j)).hasDerivWithinAt)
      (fun t ht => ?_) (fun t ht => M.hasDerivWithinAt_agentI hHc (hH t ht) j u) ?_
    · have := (hsol.hasDerivWithinAt_I j u hu t (hsub ht)).mono hsub
      rwa [hS ht] at this
    · rw [hsol.I_zero j u hu]
      simp [agentI, agentS, hH0]
  exact fun t ht => ⟨hS ht, hI ht⟩

private theorem infectedMass_zero (ρ : Measure ℝ) (j : Fin 2) {H : ℝ → ℝ} (hH0 : H 0 = 0) :
    M.infectedMass ρ j H 0 = M.I₀ * ∫ u, u ∂ρ := by
  have hI0 : ∀ u, M.agentI j H u 0 = M.I₀ := by
    intro u
    simp [agentI, agentS, hH0]
  simp only [infectedMass, hI0]
  rw [integral_mul_const, mul_comm]

-- While the most active agents of type `0` stay susceptible with positive probability on
-- `[0, b]`, the free infected density of a solution is `w 0 + w 1` there.
private theorem freeInfected_eq_of_pos (hμ : M.IsActionDistribution μ) (hsol : M.IsSolution μ S I)
    (huM : 0 < M.uM) {b : ℝ} (hb0 : 0 ≤ b) (hbT : b ≤ M.T)
    (hpos : ∀ t ∈ Icc 0 b, 0 < S 0 M.uM t) {x : ℝ → Fin 3 → ℝ}
    (hx0 : x 0 = M.reducedInit μ) (hxc : Continuous x)
    (hx : ∀ t ∈ Icc 0 M.T, HasDerivAt x (M.reducedField (fun j => M.kappa (μ j)) (x t)) t) :
    ∀ t ∈ Icc 0 b, freeInfected μ I t = x t 1 + x t 2 := by
  have hfin := hμ.isFiniteMeasure
  have hsub : Icc 0 b ⊆ Icc 0 M.T := Icc_subset_Icc_right hbT
  have huMmem : M.uM ∈ Icc M.um M.uM := ⟨M.um_le_uM, le_rfl⟩
  have hI₀ : 0 < 1 - M.I₀ := by linarith [M.I₀_lt_one]
  have hruM : 0 < M.r * M.uM := mul_pos M.r_pos huM
  -- the extension of `S 0 u_M` by constants outside `[0, b]`
  set P : ℝ → ℝ := fun t => S 0 M.uM (projIcc 0 b hb0 t) with hPdef
  have hPeq : ∀ t ∈ Icc 0 b, P t = S 0 M.uM t := fun t ht => by
    simp [hPdef, projIcc_of_mem hb0 ht]
  have hScont : ContinuousOn (S 0 M.uM) (Icc 0 b) := fun t ht =>
    ((hsol.hasDerivWithinAt_S 0 M.uM huMmem t (hsub ht)).continuousWithinAt).mono hsub
  have hPc : Continuous P :=
    hScont.comp_continuous continuous_projIcc.subtype_val fun t => (projIcc 0 b hb0 t).2
  have hPpos : ∀ t, 0 < P t := fun t => hpos _ (projIcc 0 b hb0 t).2
  -- the cumulative free infected density recovered from `S 0 u_M`
  set H : ℝ → ℝ := fun t => -Real.log (P t / (1 - M.I₀)) / (M.r * M.uM) with hHdef
  have hHc : Continuous H := by
    refine ((hPc.div_const _).log fun t => ?_).neg.div_const _
    exact (div_pos (hPpos t) hI₀).ne'
  have hH0 : H 0 = 0 := by
    simp only [hHdef, hPeq 0 ⟨le_rfl, hb0⟩, hsol.S_zero 0 M.uM huMmem]
    rw [div_self hI₀.ne', Real.log_one, neg_zero, zero_div]
  have hH : ∀ t ∈ Icc 0 b, HasDerivWithinAt H (freeInfected μ I t) (Icc 0 b) t := by
    intro t ht
    have hSd := (hsol.hasDerivWithinAt_S 0 M.uM huMmem t (hsub ht)).mono hsub
    have hPd : HasDerivWithinAt P (-(M.r * M.uM * S 0 M.uM t * freeInfected μ I t))
        (Icc 0 b) t := hSd.congr (fun t' ht' => hPeq t' ht') (hPeq t ht)
    have hlog := (hPd.div_const (1 - M.I₀)).log (div_pos (hPpos t) hI₀).ne'
    refine (hlog.neg.div_const (M.r * M.uM)).congr_deriv ?_
    rw [hPeq t ht]
    have hSt : 0 < S 0 M.uM t := hpos t ht
    have hr := M.r_pos.ne'
    have huM' := huM.ne'
    field_simp
  -- the explicit agents and the reduced system on `[0, b]`
  have hag := fun j u hu => M.eq_agent_of_cumulative hsol hbT hHc hH0 hH j (u := u) hu
  have hfree : ∀ t ∈ Icc 0 b,
      freeInfected μ I t = M.infectedMass (μ 0) 0 H t + M.infectedMass (μ 1) 1 H t := by
    intro t ht
    simp only [freeInfected, Fin.sum_univ_two, infectedMass]
    congr 1 <;> refine integral_congr_ae ?_ <;>
      filter_upwards [ae_mem_Icc (hμ _).2] with u hu <;> rw [(hag _ u hu t ht).2]
  set y : ℝ → Fin 3 → ℝ := fun t =>
    ![H t, M.infectedMass (μ 0) 0 H t, M.infectedMass (μ 1) 1 H t] with hydef
  have hy : ∀ t ∈ Icc 0 b,
      HasDerivWithinAt y (M.reducedField (fun j => M.kappa (μ j)) (y t)) (Icc 0 b) t := by
    intro t ht
    have hd0 := M.hasDerivWithinAt_infectedMass (hμ 0).2 hHc 0 ht (hH t ht)
    have hd1 := M.hasDerivWithinAt_infectedMass (hμ 1).2 hHc 1 ht (hH t ht)
    rw [hasDerivWithinAt_pi]
    intro i
    fin_cases i
    · simpa [hydef, hfree t ht] using hH t ht
    · simpa [hydef, hfree t ht] using hd0
    · simpa [hydef, hfree t ht] using hd1
  have hyc : ContinuousOn y (Icc 0 b) := fun t ht => (hy t ht).continuousWithinAt
  have hy0 : y 0 = x 0 := by
    rw [hx0]
    funext i
    fin_cases i
    · simp [hydef, hH0]
    · simp [hydef, M.infectedMass_zero _ _ hH0]
      rfl
    · simp [hydef, M.infectedMass_zero _ _ hH0]
      rfl
  have heq := M.reduced_unique (fun j => contDiff_kappa (hμ j).2) hyc
    (fun t ht => (hy t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) hxc.continuousOn
    (fun t ht => (hx t (hsub (Ico_subset_Icc_self ht))).hasDerivWithinAt) hy0
  intro t ht
  have h1 := congrFun (heq ht) 1
  have h2 := congrFun (heq ht) 2
  simp only [hydef] at h1 h2
  rw [hfree t ht]
  simpa using congrArg₂ (· + ·) h1 h2


-- The most active agents of type `0` stay susceptible with positive probability on `[0, T]`.
private theorem susceptible_pos (hμ : M.IsActionDistribution μ) (hsol : M.IsSolution μ S I)
    (huM : 0 < M.uM) {x : ℝ → Fin 3 → ℝ} (hx0 : x 0 = M.reducedInit μ) (hxc : Continuous x)
    (hx : ∀ t ∈ Icc 0 M.T, HasDerivAt x (M.reducedField (fun j => M.kappa (μ j)) (x t)) t) :
    ∀ t ∈ Icc 0 M.T, 0 < S 0 M.uM t := by
  have huMmem : M.uM ∈ Icc M.um M.uM := ⟨M.um_le_uM, le_rfl⟩
  set z : ℝ → ℝ := fun t => x t 0 with hzdef
  have hzc : Continuous z := (continuous_apply 0).comp hxc
  have hz0 : z 0 = 0 := by simp [hzdef, hx0]
  have hid : ∀ b, 0 ≤ b → b ≤ M.T → (∀ t ∈ Icc 0 b, 0 < S 0 M.uM t) →
      ∀ t ∈ Icc 0 b, S 0 M.uM t = M.agentS z M.uM t := by
    intro b hb0 hbT hpos
    have hfree := M.freeInfected_eq_of_pos hμ hsol huM hb0 hbT hpos hx0 hxc hx
    have hz : ∀ t ∈ Icc 0 b, HasDerivWithinAt z (freeInfected μ I t) (Icc 0 b) t := by
      intro t ht
      rw [hfree t ht]
      simpa using (hasDerivAt_pi.1 (hx t (Icc_subset_Icc_right hbT ht)) 0).hasDerivWithinAt
    exact fun t ht => (M.eq_agent_of_cumulative hsol hbT hzc hz0 hz 0 huMmem t ht).1
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, hP₁⟩ := hcon
  have hPc : ContinuousOn (S 0 M.uM) (Icc 0 M.T) := fun t ht =>
    (hsol.hasDerivWithinAt_S 0 M.uM huMmem t ht).continuousWithinAt
  set E := {t ∈ Icc 0 M.T | S 0 M.uM t ≤ 0} with hEdef
  have hEc : IsClosed E := hPc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hEne : E.Nonempty := ⟨t₁, ht₁, hP₁⟩
  have hEbdd : BddBelow E := ⟨0, fun t ht => ht.1.1⟩
  set τ := sInf E with hτdef
  have hτE : τ ∈ E := hEc.csInf_mem hEne hEbdd
  have hτlow : ∀ t ∈ Icc 0 M.T, t < τ → 0 < S 0 M.uM t := fun t ht htτ => by
    by_contra h
    push Not at h
    exact absurd (csInf_le hEbdd ⟨ht, h⟩) (not_le.2 htτ)
  have hτpos : 0 < τ := by
    rcases hτE.1.1.eq_or_lt with h | h
    · exfalso
      have h2 := hτE.2
      rw [← h, hsol.S_zero 0 M.uM huMmem] at h2
      linarith [M.I₀_lt_one]
    · exact h
  have hagree : ∀ t ∈ Ico 0 τ, S 0 M.uM t = M.agentS z M.uM t := by
    intro t ht
    have htT : t ≤ M.T := ht.2.le.trans hτE.1.2
    exact hid t ht.1 htT (fun t' ht' => hτlow t' ⟨ht'.1, ht'.2.trans htT⟩
      (ht'.2.trans_lt ht.2)) t ⟨ht.1, le_rfl⟩
  have hQc : Continuous (M.agentS z M.uM) :=
    (M.continuous_agentS hzc).comp (continuous_const.prodMk continuous_id)
  have h1 : Tendsto (S 0 M.uM) (𝓝[<] τ) (𝓝 (S 0 M.uM τ)) := by
    have h3 : ContinuousWithinAt (S 0 M.uM) (Ico 0 τ) τ :=
      (hPc τ hτE.1).mono (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hτE.1.2))
    rw [ContinuousWithinAt, nhdsWithin_Ico_eq_nhdsLT hτpos] at h3
    exact h3
  have h2 : Tendsto (M.agentS z M.uM) (𝓝[<] τ) (𝓝 (M.agentS z M.uM τ)) :=
    hQc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : S 0 M.uM =ᶠ[𝓝[<] τ] M.agentS z M.uM := by
    rw [← nhdsWithin_Ico_eq_nhdsLT hτpos]
    filter_upwards [self_mem_nhdsWithin] with t ht using hagree t ht
  have heq := tendsto_nhds_unique_of_eventuallyEq h1 h2 hev
  have hQpos : 0 < M.agentS z M.uM τ :=
    mul_pos (by linarith [M.I₀_lt_one]) (Real.exp_pos _)
  linarith [hτE.2]

-- The free infected density of every solution is `w 0 + w 1` on `[0, T]`.
private theorem freeInfected_eq_of_isSolution (hμ : M.IsActionDistribution μ)
    (hsol : M.IsSolution μ S I) {x : ℝ → Fin 3 → ℝ} (hx0 : x 0 = M.reducedInit μ)
    (hxc : Continuous x)
    (hx : ∀ t ∈ Icc 0 M.T, HasDerivAt x (M.reducedField (fun j => M.kappa (μ j)) (x t)) t) :
    ∀ t ∈ Icc 0 M.T, freeInfected μ I t = x t 1 + x t 2 := by
  rcases M.uM_nonneg.eq_or_lt with h | h
  · intro t ht
    have hzero : ∀ J : Fin 2 → ℝ → ℝ → ℝ, freeInfected μ J t = 0 := by
      intro J
      simp only [freeInfected]
      refine Finset.sum_eq_zero fun j _ => integral_eq_zero_of_ae ?_
      filter_upwards [ae_mem_Icc (hμ j).2] with u hu
      have : u = 0 := le_antisymm (hu.2.trans_eq h.symm) (M.um_nonneg.trans hu.1)
      simp [this]
    rw [hzero, ← (M.isSolution_of_reduced hμ hx0 hxc hx).2 t ht, hzero]
  · exact M.freeInfected_eq_of_pos hμ hsol h M.T_nonneg le_rfl
      (M.susceptible_pos hμ hsol h hx0 hxc hx) hx0 hxc hx

-- Every solution has the explicit probabilities built from the reduced system.
private theorem eq_agent_of_isSolution (hμ : M.IsActionDistribution μ) (hsol : M.IsSolution μ S I)
    {x : ℝ → Fin 3 → ℝ} (hx0 : x 0 = M.reducedInit μ) (hxc : Continuous x)
    (hx : ∀ t ∈ Icc 0 M.T, HasDerivAt x (M.reducedField (fun j => M.kappa (μ j)) (x t)) t) :
    ∀ j, ∀ u ∈ Icc M.um M.uM, ∀ t ∈ Icc 0 M.T,
      S j u t = M.agentS (fun t => x t 0) u t ∧ I j u t = M.agentI j (fun t => x t 0) u t := by
  have hfree := M.freeInfected_eq_of_isSolution hμ hsol hx0 hxc hx
  have hz : ∀ t ∈ Icc 0 M.T,
      HasDerivWithinAt (fun t => x t 0) (freeInfected μ I t) (Icc 0 M.T) t := by
    intro t ht
    rw [hfree t ht]
    simpa using (hasDerivAt_pi.1 (hx t ht) 0).hasDerivWithinAt
  exact fun j u hu => M.eq_agent_of_cumulative hsol le_rfl ((continuous_apply 0).comp hxc)
    (by simp [hx0]) hz j hu

end Uniqueness

/-! ### Well-posedness and the infection pressure -/

section WellPosed

variable {μ : Fin 2 → Measure ℝ}

/-- **Well-posedness of the two-type distancing epidemic.** For action distributions `μ`, the
system has a solution; any two solutions agree for `u ∈ [u_m, u_M]` and `t ∈ [0, T]`; and every
solution is jointly continuous in `(u, t)` on `[u_m, u_M] × [0, T]`, in particular continuous in
`u`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Proposition 1
(proof in Appendix A, which shows existence and uniqueness in `C([0, T], X)` with
`X = C([u_m, u_M], ℝ⁴) × ℝ`, and continuity in `u`). -/
theorem existsUnique_solution (hμ : M.IsActionDistribution μ) :
    (∃ S I, M.IsSolution μ S I) ∧
    (∀ S I S' I', M.IsSolution μ S I → M.IsSolution μ S' I' →
      ∀ j, ∀ u ∈ Icc M.um M.uM, ∀ t ∈ Icc 0 M.T, S j u t = S' j u t ∧ I j u t = I' j u t) ∧
    (∀ S I, M.IsSolution μ S I → ∀ j,
      ContinuousOn (fun p : ℝ × ℝ => S j p.1 p.2) (Icc M.um M.uM ×ˢ Icc 0 M.T) ∧
      ContinuousOn (fun p : ℝ × ℝ => I j p.1 p.2) (Icc M.um M.uM ×ˢ Icc 0 M.T)) := by
  obtain ⟨x, hx0, hxc, hx⟩ := M.exists_reducedSolution hμ
  have hx' := fun t ht => (hx t ht).1
  refine ⟨⟨_, _, (M.isSolution_of_reduced hμ hx0 hxc hx').1⟩, ?_, ?_⟩
  · intro S I S' I' h h' j u hu t ht
    have e := M.eq_agent_of_isSolution hμ h hx0 hxc hx' j u hu t ht
    have e' := M.eq_agent_of_isSolution hμ h' hx0 hxc hx' j u hu t ht
    exact ⟨e.1.trans e'.1.symm, e.2.trans e'.2.symm⟩
  · intro S I h j
    have hzc : Continuous fun t => x t 0 := (continuous_apply 0).comp hxc
    constructor
    · refine (M.continuous_agentS hzc).continuousOn.congr fun p hp => ?_
      exact (M.eq_agent_of_isSolution hμ h hx0 hxc hx' j p.1 hp.1 p.2 hp.2).1
    · refine (M.continuous_agentI hzc j).continuousOn.congr fun p hp => ?_
      exact (M.eq_agent_of_isSolution hμ h hx0 hxc hx' j p.1 hp.1 p.2 hp.2).2

/-- **The solution of the two-type distancing epidemic.** A solution `(S, I)` of the system for
the action distributions `μ`, chosen, when one exists, and the zero families otherwise.

Source: standard; not stated in the cited source (the choice of a solution). -/
noncomputable def solution (μ : Fin 2 → Measure ℝ) :
    (Fin 2 → ℝ → ℝ → ℝ) × (Fin 2 → ℝ → ℝ → ℝ) :=
  open Classical in
  if h : ∃ p : (Fin 2 → ℝ → ℝ → ℝ) × (Fin 2 → ℝ → ℝ → ℝ), M.IsSolution μ p.1 p.2
  then h.choose else 0

theorem isSolution_solution (hμ : M.IsActionDistribution μ) :
    M.IsSolution μ (M.solution μ).1 (M.solution μ).2 := by
  obtain ⟨S, I, h⟩ := (M.existsUnique_solution hμ).1
  have hex : ∃ p : (Fin 2 → ℝ → ℝ → ℝ) × (Fin 2 → ℝ → ℝ → ℝ), M.IsSolution μ p.1 p.2 :=
    ⟨(S, I), h⟩
  simp only [solution, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- **Infection pressure of the two-type distancing epidemic.** `F(μ) = r ∫₀ᵀ I^f(t) dt`, the
integral of the free infected density `I^f` of `solution M μ`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Section 2. -/
noncomputable def infectionPressure (μ : Fin 2 → Measure ℝ) : ℝ :=
  M.r * ∫ t in (0)..M.T, freeInfected μ (M.solution μ).2 t

-- The infection pressure is `r z(T)` for the reduced system.
theorem infectionPressure_eq (hμ : M.IsActionDistribution μ) {x : ℝ → Fin 3 → ℝ}
    (hx0 : x 0 = M.reducedInit μ) (hxc : Continuous x)
    (hx : ∀ t ∈ Icc 0 M.T, HasDerivAt x (M.reducedField (fun j => M.kappa (μ j)) (x t)) t) :
    M.infectionPressure μ = M.r * x M.T 0 := by
  have hfree := M.freeInfected_eq_of_isSolution hμ (M.isSolution_solution hμ) hx0 hxc hx
  have hint : ∫ t in (0)..M.T, freeInfected μ (M.solution μ).2 t =
      ∫ t in (0)..M.T, (x t 1 + x t 2) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le M.T_nonneg] at ht
    exact hfree t ht
  have hcont : Continuous fun t => x t 1 + x t 2 :=
    ((continuous_apply 1).comp hxc).add ((continuous_apply 2).comp hxc)
  have hftc : ∫ t in (0)..M.T, (x t 1 + x t 2) = x M.T 0 - x 0 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => x t 0) (fun t ht => ?_)
      (hcont.intervalIntegrable 0 M.T)
    rw [uIcc_of_le M.T_nonneg] at ht
    simpa using hasDerivAt_pi.1 (hx t ht) 0
  rw [infectionPressure, hint, hftc, hx0]
  simp


theorem infectionPressure_nonneg (hμ : M.IsActionDistribution μ) :
    0 ≤ M.infectionPressure μ := by
  obtain ⟨x, hx0, hxc, hx⟩ := M.exists_reducedSolution hμ
  rw [M.infectionPressure_eq hμ hx0 hxc fun t ht => (hx t ht).1]
  exact mul_nonneg M.r_pos.le ((hx M.T ⟨M.T_nonneg, le_rfl⟩).2.1 0)

-- The infected activity masses of the reduced system decay at most exponentially.
private theorem reduced_lower (hμ : M.IsActionDistribution μ) {x : ℝ → Fin 3 → ℝ}
    (hx0 : x 0 = M.reducedInit μ)
    (hx : ∀ t ∈ Icc 0 M.T, HasDerivAt x (M.reducedField (fun j => M.kappa (μ j)) (x t)) t ∧
      ∀ i, 0 ≤ x t i) (j : Fin 2) :
    ∀ t ∈ Icc 0 M.T, Real.exp (-(M.α j * t)) * (M.I₀ * ∫ u, u ∂μ j) ≤ x t j.succ := by
  set g : ℝ → ℝ := fun t => Real.exp (M.α j * t) * x t j.succ with hgdef
  have hgd : ∀ t ∈ Icc 0 M.T, HasDerivAt g (Real.exp (M.α j * t) * (M.c *
      M.kappa (μ j) (x t 0) * (x t 1 + x t 2))) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => x t j.succ)
        (M.reducedField (fun j => M.kappa (μ j)) (x t) j.succ) t :=
      hasDerivAt_pi.1 (hx t ht).1 j.succ
    refine ((hasDerivAt_exp_mul (M.α j) t).mul h1).congr_deriv ?_
    simp only [reducedField_succ]
    ring
  have hmono : MonotoneOn g (Icc 0 M.T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 M.T)
      (fun t ht => (hgd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hgd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [(hgd t (interior_subset ht)).deriv]
    have hnn := (hx t (interior_subset ht)).2
    have := M.c_pos
    have := kappa_nonneg (hμ j).2 (x t 0)
    have := add_nonneg (hnn 1) (hnn 2)
    positivity
  intro t ht
  have h0 : g 0 ≤ g t := hmono ⟨le_rfl, M.T_nonneg⟩ ht ht.1
  simp only [hgdef, mul_zero, Real.exp_zero, one_mul, hx0, reducedInit_succ] at h0
  have hexp : Real.exp (-(M.α j * t)) * Real.exp (M.α j * t) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp (-(M.α j * t)) * (M.I₀ * ∫ u, u ∂μ j)
      ≤ Real.exp (-(M.α j * t)) * (Real.exp (M.α j * t) * x t j.succ) :=
        mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
    _ = x t j.succ := by rw [← mul_assoc, hexp, one_mul]

-- The infection pressure is positive when `T > 0` and some type has positive mean action.
theorem infectionPressure_pos (hμ : M.IsActionDistribution μ) (hT : 0 < M.T)
    (hm : 0 < ∫ u, u ∂μ 0 + ∫ u, u ∂μ 1) : 0 < M.infectionPressure μ := by
  obtain ⟨x, hx0, hxc, hx⟩ := M.exists_reducedSolution hμ
  have hx' : ∀ t ∈ Icc 0 M.T, HasDerivAt x (M.reducedField (fun j => M.kappa (μ j)) (x t)) t ∧
      ∀ i, 0 ≤ x t i := fun t ht => ⟨(hx t ht).1, (hx t ht).2.1⟩
  rw [M.infectionPressure_eq hμ hx0 hxc fun t ht => (hx t ht).1]
  refine mul_pos M.r_pos ?_
  have hcont : Continuous fun t => x t 1 + x t 2 :=
    ((continuous_apply 1).comp hxc).add ((continuous_apply 2).comp hxc)
  have hftc : ∫ t in (0)..M.T, (x t 1 + x t 2) = x M.T 0 - x 0 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => x t 0) (fun t ht => ?_)
      (hcont.intervalIntegrable 0 M.T)
    rw [uIcc_of_le M.T_nonneg] at ht
    simpa using hasDerivAt_pi.1 (hx t ht).1 0
  have hx00 : x 0 0 = 0 := by simp [hx0]
  suffices hpos : 0 < ∫ t in (0)..M.T, (x t 1 + x t 2) by
    rwa [hftc, hx00, sub_zero] at hpos
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable 0 M.T)
    (fun t ht => ?_) hT
  have htI : t ∈ Icc 0 M.T := Ioo_subset_Icc_self ht
  have l0 := M.reduced_lower hμ hx0 hx' 0 t htI
  have l1 := M.reduced_lower hμ hx0 hx' 1 t htI
  have hm0 := hμ.integral_id_nonneg 0
  have hm1 := hμ.integral_id_nonneg 1
  have e0 := Real.exp_pos (-(M.α 0 * t))
  have e1 := Real.exp_pos (-(M.α 1 * t))
  have hI := M.I₀_pos
  have key : 0 < Real.exp (-(M.α 0 * t)) * (M.I₀ * ∫ u, u ∂μ 0) +
      Real.exp (-(M.α 1 * t)) * (M.I₀ * ∫ u, u ∂μ 1) := by
    rcases hm0.eq_or_lt with h0 | h0
    · have h1 : 0 < ∫ u, u ∂μ 1 := by linarith
      have := mul_pos e1 (mul_pos hI h1)
      rw [← h0]; simpa using this
    · have := mul_pos e0 (mul_pos hI h0)
      have := mul_nonneg e1.le (mul_nonneg hI.le hm1)
      linarith
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at l0 l1
  linarith

end WellPosed

end Model

end Domains.Biology.Epidemiology.EquityConstrainedDistancing
