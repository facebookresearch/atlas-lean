/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.LiminfLimsup
import Domains.Biology.Dynamics.MichaelisMenten
import Domains.Biology.Epidemiology.BehavioralFeedbackSIR.Basic
import MathlibExt.Analysis.ODE.ComparisonBounds
import MathlibExt.Analysis.ODE.RectangularInvariant
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Tumor–estrogen–fat model of ER-positive breast cancer

Akman, Arendt, Geisler, Kristensen, Frigessi and Köhn-Luque model an estrogen-receptor-positive
breast tumor in mice by its volume `T(t)`, the intratumoral estrogen concentration `E(t)` and the
volume `F(t)` of adjacent fat at time `t ≥ 0` (days). Fat produces estrogen, which washes out,
estrogen drives tumor growth with Michaelis–Menten saturation, and tumor cells consume fat:

`T' = k₁ E / (a₁ + E) · T (1 - m₁ T)`,   `E' = r F - μ E`,   `F' = -α T F`,

with positive parameters `k₁, a₁, m₁, r, μ, α` (`Params`). A solution (`IsSolution`) is a triple
of real functions with these derivatives at every `t ≥ 0`, taken within `[0, ∞)`.

For non-negative initial values `T₀, E₀, F₀` (`isSolution_spec`):

* there is a solution with `(T, E, F)(0) = (T₀, E₀, F₀)`, and any two such solutions agree on
  `[0, ∞)`;
* every such solution is non-negative and bounded on `[0, ∞)`, with `F(t) ≤ F₀` and
  `T(t) ≤ max(T₀, 1/m₁)` for all `t ≥ 0`, and `limsup_{t→∞} E(t) ≤ r F₀ / μ`;
* at every `t ≥ 0` with `T(t) > 1/m₁`, `T'(t) > k₁ T(t) (1 - m₁ T(t))`;
* if `T₀ > 1/m₁`, then `T(t)` converges to a limit `L > 1/m₁` as `t → ∞`, so
  `limsup_{t→∞} T(t) > 1/m₁`.

The last two items concern the source's proof of its Proposition 1, which prints the inequality
`T' ≤ k₁ T (1 - m₁ T)` ((2.5)) and the conclusion `limsup m₁ T ≤ 1/m₁` ((2.6)), read as
`limsup T ≤ 1/m₁`: the inequality fails wherever `T > 1/m₁`, and the conclusion fails whenever
`T₀ > 1/m₁`. The bound `T(t) ≤ max(T₀, 1/m₁)` replaces it.

## Main definitions and results

* `Params`: the six positive parameters.
* `IsSolution`: solutions of the model on `[0, ∞)`.
* `isSolution_spec`: existence, uniqueness, non-negativity and the bounds above.

## Implementation notes

States are packed as `![T, E, F] : Fin 3 → ℝ`. The field points into the box
`[0, max(T₀, 1/m₁)] × [0, max(E₀, r F₀/μ)] × [0, F₀]` on its faces and is `C¹` where
`a₁ + E > 0`, hence Lipschitz on the box, so
`MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc` gives a solution that stays in it. Any
solution agrees with that one on `[0, ∞)`: the field is Lipschitz on a neighbourhood of the box,
so by Mathlib's `ODE_solution_unique_of_mem_Icc_right` the set of times where they agree is open to
the right, and it is closed. The bound on `E` is
`MathlibExt.Analysis.ODE.ComparisonBounds.le_of_decay` for `E' = -μ E + r F` with `r F ≤ r F₀`.
The growth rate `g(E) = k₁ E / (a₁ + E)` is the Michaelis–Menten rate
`MathlibExt.Biology.Dynamics.MichaelisMenten.mmRate k₁ a₁ E`, and its bounds `0 ≤ g(E) < k₁` for
`E ≥ 0` are that module's `mmRate_nonneg_and_le` and `mmRate_lt`.
When `T₀ > 1/m₁`, the integrating factor
`Domains.Biology.Epidemiology.BehavioralFeedbackSIR.eq_mul_exp_integral_of_right` gives
`m₁ T - 1 = (m₁ T₀ - 1) exp(-∫₀ᵗ m₁ g(E) T)` with `g(E) = k₁ E / (a₁ + E) ≤ k₁ E / a₁`, so `T`
decreases and stays above `1/m₁`; then `∫₀ᵗ F ≤ m₁ ∫₀ᵗ T F ≤ m₁ F₀ / α` and
`μ ∫₀ᵗ E ≤ E₀ + r ∫₀ᵗ F` bound the exponent, which keeps `T` above a constant `> 1/m₁`.

## References

* T. Akman, L. M. Arendt, J. Geisler, V. N. Kristensen, A. Frigessi and A. Köhn-Luque,
  "Modeling of Mouse Experiments Suggests that Optimal Anti-Hormonal Treatment for Breast Cancer
  is Diet-Dependent", Bulletin of Mathematical Biology 86 (2024), 42; arXiv:2301.10553,
  Section 2.2 (the model (2.1)) and Section 2.3 (Proposition 1 and its proof).
-/

@[expose] public section

open Filter Set Topology Real

namespace Domains.Biology.CancerGenomics.TumorEstrogenFat

/-- **Parameters of the tumor–estrogen–fat model.** The six parameters of the model of an
estrogen-receptor-positive breast tumor (`IsSolution`), all positive: the maximal tumor growth
rate `k₁`, the estrogen concentration `a₁` at which the growth rate is half-maximal, the inverse
carrying capacity `m₁` of the tumor, the rate `r` of estrogen production per unit fat volume, the
estrogen washout rate `μ` and the rate `α` of fat consumption by tumor cells.

Source: T. Akman, L. M. Arendt, J. Geisler, V. N. Kristensen, A. Frigessi and A. Köhn-Luque,
arXiv:2301.10553, Section 2.2, which introduces these six parameters, with these meanings, as
non-negative real numbers; here they are positive, as on the page that states the model. -/
structure Params where
  /-- The maximal tumor growth rate `k₁`. -/
  k₁ : ℝ
  /-- The half-saturation estrogen concentration `a₁`. -/
  a₁ : ℝ
  /-- The inverse carrying capacity `m₁` of the tumor. -/
  m₁ : ℝ
  /-- The rate `r` of estrogen production per unit fat volume. -/
  r : ℝ
  /-- The estrogen washout rate `μ`. -/
  μ : ℝ
  /-- The rate `α` of fat consumption by tumor cells. -/
  α : ℝ
  k₁_pos : 0 < k₁
  a₁_pos : 0 < a₁
  m₁_pos : 0 < m₁
  r_pos : 0 < r
  μ_pos : 0 < μ
  α_pos : 0 < α

/-- **Solutions of the tumor–estrogen–fat model.** `IsSolution p T E F` says that the tumor volume
`T`, the intratumoral estrogen concentration `E` and the volume `F` of adjacent fat, as functions
of the time `t` (days), solve the model with parameters `p` for `t ≥ 0`: at every `t ≥ 0`,

`T' = k₁ E / (a₁ + E) · T (1 - m₁ T)`,   `E' = r F - μ E`,   `F' = -α T F`,

the derivatives taken within `[0, ∞)`, so one-sided at `t = 0`. Values at times `t < 0` are not
constrained, the initial values are not part of the predicate, and the quotient is Lean's
division, with `x / 0 = 0`.

Source: T. Akman, L. M. Arendt, J. Geisler, V. N. Kristensen, A. Frigessi and A. Köhn-Luque,
arXiv:2301.10553, Section 2.2, system (2.1), solved for `t ≥ 0` as in Proposition 1 (Section 2.3);
derivatives within `[0, ∞)`, one-sided at `t = 0`, are the standard notion of a solution on
`[0, ∞)`. -/
structure IsSolution (p : Params) (T E F : ℝ → ℝ) : Prop where
  deriv_tumor : ∀ t, 0 ≤ t →
    HasDerivWithinAt T (p.k₁ * E t / (p.a₁ + E t) * T t * (1 - p.m₁ * T t)) (Ici 0) t
  deriv_estrogen : ∀ t, 0 ≤ t → HasDerivWithinAt E (p.r * F t - p.μ * E t) (Ici 0) t
  deriv_fat : ∀ t, 0 ≤ t → HasDerivWithinAt F (-(p.α * T t * F t)) (Ici 0) t

variable (p : Params)

-- The right-hand side of the model on states `y = ![T, E, F] : Fin 3 → ℝ`.
private noncomputable def field (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p.k₁ * y 1 / (p.a₁ + y 1) * y 0 * (1 - p.m₁ * y 0), p.r * y 2 - p.μ * y 1,
    -(p.α * y 0 * y 2)]

-- The field is `C¹` where `a₁ + E > 0`.
private lemma contDiffOn_field : ContDiffOn ℝ 1 (field p) {y : Fin 3 → ℝ | -p.a₁ < y 1} := by
  refine contDiffOn_pi.2 fun i => ?_
  fin_cases i
  · simp only [field, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    refine ContDiffOn.mul (ContDiffOn.mul (ContDiffOn.div ?_ ?_ ?_) ?_) ?_
    · exact (by fun_prop : ContDiff ℝ 1 fun y : Fin 3 → ℝ => p.k₁ * y 1).contDiffOn
    · exact (by fun_prop : ContDiff ℝ 1 fun y : Fin 3 → ℝ => p.a₁ + y 1).contDiffOn
    · intro y hy
      change -p.a₁ < y 1 at hy
      linarith
    · exact (by fun_prop : ContDiff ℝ 1 fun y : Fin 3 → ℝ => y 0).contDiffOn
    · exact (by fun_prop : ContDiff ℝ 1 fun y : Fin 3 → ℝ => 1 - p.m₁ * y 0).contDiffOn
  · simp only [field, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (by fun_prop : ContDiff ℝ 1 fun y : Fin 3 → ℝ => p.r * y 2 - p.μ * y 1).contDiffOn
  · simp only [field, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    exact (by fun_prop : ContDiff ℝ 1 fun y : Fin 3 → ℝ => -(p.α * y 0 * y 2)).contDiffOn

-- The upper corner of the box `[0, max T₀ (1 / m₁)] × [0, max E₀ (r F₀ / μ)] × [0, F₀]`.
private noncomputable def corner (T₀ E₀ F₀ : ℝ) : Fin 3 → ℝ :=
  ![max T₀ (1 / p.m₁), max E₀ (p.r * F₀ / p.μ), F₀]

-- The field points into the box on each of its faces.
private lemma field_inward {T₀ E₀ F₀ : ℝ} (hF₀ : 0 ≤ F₀) :
    ∀ y ∈ Icc (0 : Fin 3 → ℝ) (corner p T₀ E₀ F₀), ∀ i : Fin 3,
      (y i = (0 : Fin 3 → ℝ) i → 0 ≤ field p y i) ∧
        (y i = corner p T₀ E₀ F₀ i → field p y i ≤ 0) := by
  intro y hy i
  have h0 : 0 ≤ y 0 := hy.1 0
  have h1 : 0 ≤ y 1 := hy.1 1
  have h2 : 0 ≤ y 2 := hy.1 2
  have hF : y 2 ≤ F₀ := hy.2 2
  have hg : 0 ≤ p.k₁ * y 1 / (p.a₁ + y 1) :=
    (MathlibExt.Biology.Dynamics.MichaelisMenten.mmRate_nonneg_and_le p.k₁_pos.le p.a₁_pos h1).1
  fin_cases i
  · simp only [field, corner, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Pi.zero_apply]
    refine ⟨fun h => by rw [h]; simp, fun h => ?_⟩
    have hm : 1 - p.m₁ * y 0 ≤ 0 := by
      have := le_max_right T₀ (1 / p.m₁)
      rw [← h, div_le_iff₀ p.m₁_pos] at this
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hg h0) hm
  · simp only [field, corner, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.zero_apply]
    refine ⟨fun h => by rw [h]; nlinarith [p.r_pos], fun h => ?_⟩
    have hE := le_max_right E₀ (p.r * F₀ / p.μ)
    rw [← h, div_le_iff₀ p.μ_pos] at hE
    nlinarith [p.r_pos]
  · simp only [field, corner, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, Pi.zero_apply]
    refine ⟨fun h => by rw [h]; simp, fun h => ?_⟩
    rw [h]
    have := mul_nonneg (mul_nonneg p.α_pos.le h0) hF₀
    linarith

-- A solution of the packed system that starts in the box and stays there, with two-sided
-- derivatives at every `t ≥ 0`.
private lemma exists_box_solution {T₀ E₀ F₀ : ℝ} (hT₀ : 0 ≤ T₀) (hE₀ : 0 ≤ E₀) (hF₀ : 0 ≤ F₀) :
    ∃ x : ℝ → Fin 3 → ℝ, x 0 = ![T₀, E₀, F₀] ∧
      (∀ t, 0 ≤ t → x t ∈ Icc (0 : Fin 3 → ℝ) (corner p T₀ E₀ F₀)) ∧
      ∀ t, 0 ≤ t → HasDerivAt x (field p (x t)) t := by
  have hx₀ : ![T₀, E₀, F₀] ∈ Icc (0 : Fin 3 → ℝ) (corner p T₀ E₀ F₀) := by
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
      simp [corner, hT₀, hE₀, hF₀]
  have hsub : Icc (0 : Fin 3 → ℝ) (corner p T₀ E₀ F₀) ⊆ {y : Fin 3 → ℝ | -p.a₁ < y 1} :=
    fun y hy => by
      have := hy.1 1
      simp only [Pi.zero_apply] at this
      change -p.a₁ < y 1
      linarith [p.a₁_pos]
  obtain ⟨K, hK⟩ := ((contDiffOn_field p).mono hsub).exists_lipschitzOnWith one_ne_zero
    (convex_Icc _ _) isCompact_Icc
  obtain ⟨x, hx0, hbox, hder⟩ := MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc
    (hx₀.1.trans hx₀.2) hK (field_inward p hF₀) 0 hx₀
  exact ⟨x, hx0, fun t ht => hbox t ht, fun t ht => hder t ht⟩

-- A solution of the packed system on `[0, ∞)` agrees there with a solution that stays in the box,
-- since the field is Lipschitz on a neighbourhood of the box.
private lemma eqOn_of_box {T₀ E₀ F₀ : ℝ} {x y : ℝ → Fin 3 → ℝ}
    (hxbox : ∀ t, 0 ≤ t → x t ∈ Icc (0 : Fin 3 → ℝ) (corner p T₀ E₀ F₀))
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (field p (x t)) t)
    (hy : ∀ t, 0 ≤ t → HasDerivWithinAt y (field p (y t)) (Ici 0) t) (h0 : y 0 = x 0) :
    EqOn y x (Ici 0) := by
  set δ := p.a₁ / 2 with hδ
  have hδpos : 0 < δ := half_pos p.a₁_pos
  set B : Set (Fin 3 → ℝ) := Icc (fun _ => -δ) (fun i => corner p T₀ E₀ F₀ i + δ)
  have hBU : B ⊆ {z : Fin 3 → ℝ | -p.a₁ < z 1} := fun z hz => by
    have := hz.1 1
    change -p.a₁ < z 1
    linarith [p.a₁_pos]
  obtain ⟨K, hK⟩ := ((contDiffOn_field p).mono hBU).exists_lipschitzOnWith one_ne_zero
    (convex_Icc _ _) isCompact_Icc
  have hball : ∀ z ∈ Icc (0 : Fin 3 → ℝ) (corner p T₀ E₀ F₀), Metric.ball z δ ⊆ B := by
    intro z hz w hw
    rw [Metric.mem_ball, dist_pi_lt_iff hδpos] at hw
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h1 := hz.1 i
      have h2 := hw i
      rw [Real.dist_eq, abs_lt] at h2
      simp only [Pi.zero_apply] at h1
      linarith
    · have h1 := hz.2 i
      have h2 := hw i
      rw [Real.dist_eq, abs_lt] at h2
      linarith
  have hboxB : Icc (0 : Fin 3 → ℝ) (corner p T₀ E₀ F₀) ⊆ B := fun z hz =>
    hball z hz (Metric.mem_ball_self hδpos)
  have hycont : ContinuousOn y (Ici 0) := fun t ht => (hy t ht).continuousWithinAt
  have hxcont : ContinuousOn x (Ici 0) := fun t ht => (hx t ht).continuousAt.continuousWithinAt
  intro t ht
  have key : Icc 0 t ⊆ {u | y u = x u} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ h0 ?_
    · have hc : ContinuousOn (fun u => y u - x u) (Icc 0 t) :=
        (hycont.mono Icc_subset_Ici_self).sub (hxcont.mono Icc_subset_Ici_self)
      have := hc.preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_singleton (x := (0 : Fin 3 → ℝ)))
      convert this using 1
      ext u
      simp [sub_eq_zero, and_comm]
    · rintro u ⟨hu, hu0, -⟩
      change y u = x u at hu
      have hyu : y u ∈ Icc (0 : Fin 3 → ℝ) (corner p T₀ E₀ F₀) := hu ▸ hxbox u hu0
      have hev : ∀ᶠ v in 𝓝[≥] u, y v ∈ Metric.ball (y u) δ :=
        ((hy u hu0).continuousWithinAt.mono (Ici_subset_Ici.2 hu0))
          (Metric.ball_mem_nhds _ hδpos)
      obtain ⟨b, hub, hb⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hev
      have hIcc : Icc u b ⊆ Ici 0 := fun v hv => hu0.trans hv.1
      have heq : EqOn y x (Icc u b) :=
        ODE_solution_unique_of_mem_Icc_right (v := fun _ => field p) (s := fun _ => B) (K := K)
          (fun _ _ => hK) (hycont.mono hIcc)
          (fun v hv => (hy v (hu0.trans hv.1)).mono (Ici_subset_Ici.2 (hu0.trans hv.1)))
          (fun v hv => hball _ hyu (hb ⟨hv.1, hv.2.le⟩)) (hxcont.mono hIcc)
          (fun v hv => (hx v (hu0.trans hv.1)).hasDerivWithinAt)
          (fun v hv => hboxB (hxbox v (hu0.trans hv.1))) hu
      exact mem_of_superset (Ioo_mem_nhdsGT hub) fun v hv => heq ⟨hv.1.le, hv.2.le⟩
  exact key ⟨ht, le_rfl⟩

-- The packed curve `t ↦ ![T t, E t, F t]` of a solution solves the packed system.
private lemma IsSolution.hasDerivWithinAt_pack {T E F : ℝ → ℝ} (h : IsSolution p T E F) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => ![T s, E s, F s]) (field p ![T t, E t, F t]) (Ici 0) t := by
  rw [hasDerivWithinAt_pi]
  intro i
  fin_cases i
  · simpa [field] using h.deriv_tumor t ht
  · simpa [field] using h.deriv_estrogen t ht
  · simpa [field] using h.deriv_fat t ht

-- The coordinates of a solution of the packed system form a solution.
private lemma isSolution_of_hasDerivAt {x : ℝ → Fin 3 → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (field p (x t)) t) :
    IsSolution p (fun t => x t 0) (fun t => x t 1) (fun t => x t 2) where
  deriv_tumor t ht := by
    simpa [field] using ((hasDerivAt_pi.1 (hx t ht)) 0).hasDerivWithinAt (s := Ici 0)
  deriv_estrogen t ht := by
    simpa [field] using ((hasDerivAt_pi.1 (hx t ht)) 1).hasDerivWithinAt (s := Ici 0)
  deriv_fat t ht := by
    simpa [field] using ((hasDerivAt_pi.1 (hx t ht)) 2).hasDerivWithinAt (s := Ici 0)

-- The coordinates of a solution that stays in the box.
private lemma box_bounds {T₀ E₀ F₀ : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hxbox : ∀ t, 0 ≤ t → x t ∈ Icc (0 : Fin 3 → ℝ) (corner p T₀ E₀ F₀)) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ x t 0 ∧ x t 0 ≤ max T₀ (1 / p.m₁) ∧ 0 ≤ x t 1 ∧ x t 1 ≤ max E₀ (p.r * F₀ / p.μ) ∧
      0 ≤ x t 2 ∧ x t 2 ≤ F₀ := by
  have h := hxbox t ht
  exact ⟨h.1 0, h.2 0, h.1 1, h.2 1, h.1 2, h.2 2⟩

-- `E' = r F - μ E ≤ r F₀ - μ E` gives `limsup E ≤ r F₀ / μ` along a solution in the box.
private lemma limsup_estrogen_le {T₀ E₀ F₀ : ℝ} (hF₀ : 0 ≤ F₀) {x : ℝ → Fin 3 → ℝ}
    (hxbox : ∀ t, 0 ≤ t → x t ∈ Icc (0 : Fin 3 → ℝ) (corner p T₀ E₀ F₀))
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (field p (x t)) t) :
    limsup (fun t => x t 1) atTop ≤ p.r * F₀ / p.μ := by
  have hbound : ∀ t, 0 ≤ t → x t 1 ≤ |x 0 1| * exp (-p.μ * t) + p.r * F₀ / p.μ := by
    intro t ht
    refine MathlibExt.Analysis.ODE.ComparisonBounds.le_of_decay (w := fun s => x s 1)
      (a := fun _ => p.μ) (g := fun s => p.r * x s 2) p.μ_pos (mul_nonneg p.r_pos.le hF₀)
      (fun s hs => ?_) (fun _ _ => le_rfl) (fun s hs => ?_) ht
    · have := (hasDerivAt_pi.1 (hx s hs)) 1
      simp only [field, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at this
      convert this using 1
      ring
    · exact mul_le_mul_of_nonneg_left (box_bounds p hxbox hs).2.2.2.2.2 p.r_pos.le
  have htend : Tendsto (fun t => |x 0 1| * exp (-p.μ * t) + p.r * F₀ / p.μ) atTop
      (𝓝 (p.r * F₀ / p.μ)) := by
    have h : Tendsto (fun t => exp (-p.μ * t)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 p.μ_pos))
    simpa using (h.const_mul |x 0 1|).add_const (p.r * F₀ / p.μ)
  calc limsup (fun t => x t 1) atTop
      ≤ limsup (fun t => |x 0 1| * exp (-p.μ * t) + p.r * F₀ / p.μ) atTop :=
        limsup_le_limsup (eventually_atTop.2 ⟨0, hbound⟩)
          (isCoboundedUnder_le_of_eventually_le _
            (eventually_atTop.2 ⟨0, fun t ht => (box_bounds p hxbox ht).2.2.1⟩))
          htend.isBoundedUnder_le
    _ = p.r * F₀ / p.μ := htend.limsup_eq

-- If `T₀ > 1 / m₁`, the tumor volume of a solution in the box decreases to a limit `> 1 / m₁`:
-- `m₁ T - 1 = (m₁ T₀ - 1) exp (-∫ m₁ g(E) T)` and `∫₀^∞ E ≤ (E₀ + r m₁ F₀ / α) / μ`.
private lemma tendsto_tumor {T₀ E₀ F₀ : ℝ} (hT₀ : 1 / p.m₁ < T₀) {x : ℝ → Fin 3 → ℝ}
    (hx0 : x 0 = ![T₀, E₀, F₀])
    (hxbox : ∀ t, 0 ≤ t → x t ∈ Icc (0 : Fin 3 → ℝ) (corner p T₀ E₀ F₀))
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (field p (x t)) t) :
    ∃ L, 1 / p.m₁ < L ∧ Tendsto (fun t => x t 0) atTop (𝓝 L) := by
  have hm := p.m₁_pos
  have hw0 : 0 < p.m₁ * T₀ - 1 := by
    rw [div_lt_iff₀ hm] at hT₀
    linarith
  have hT₀pos : 0 < T₀ := lt_trans (one_div_pos.2 hm) hT₀
  have hmax : max T₀ (1 / p.m₁) = T₀ := max_eq_left hT₀.le
  have hT0' : x 0 0 = T₀ := by simp [hx0]
  have hE0' : x 0 1 = E₀ := by simp [hx0]
  have hF0' : x 0 2 = F₀ := by simp [hx0]
  have hTd : ∀ t, 0 ≤ t → HasDerivAt (fun s => x s 0)
      (p.k₁ * x t 1 / (p.a₁ + x t 1) * x t 0 * (1 - p.m₁ * x t 0)) t := fun t ht => by
    simpa [field] using (hasDerivAt_pi.1 (hx t ht)) 0
  have hEd : ∀ t, 0 ≤ t → HasDerivAt (fun s => x s 1) (p.r * x t 2 - p.μ * x t 1) t :=
    fun t ht => by simpa [field] using (hasDerivAt_pi.1 (hx t ht)) 1
  have hFd : ∀ t, 0 ≤ t → HasDerivAt (fun s => x s 2) (-(p.α * x t 0 * x t 2)) t :=
    fun t ht => by simpa [field] using (hasDerivAt_pi.1 (hx t ht)) 2
  have hcont : ∀ i, ContinuousOn (fun s => x s i) (Ici 0) := fun i t ht =>
    ((hasDerivAt_pi.1 (hx t ht)) i).continuousAt.continuousWithinAt
  have hTnn : ∀ t, 0 ≤ t → 0 ≤ x t 0 := fun t ht => (box_bounds p hxbox ht).1
  have hTle : ∀ t, 0 ≤ t → x t 0 ≤ T₀ := fun t ht => hmax ▸ (box_bounds p hxbox ht).2.1
  have hEnn : ∀ t, 0 ≤ t → 0 ≤ x t 1 := fun t ht => (box_bounds p hxbox ht).2.2.1
  have hFnn : ∀ t, 0 ≤ t → 0 ≤ x t 2 := fun t ht => (box_bounds p hxbox ht).2.2.2.2.1
  have hden : ∀ t, 0 ≤ t → 0 < p.a₁ + x t 1 := fun t ht => by linarith [hEnn t ht, p.a₁_pos]
  have hg : ∀ t, 0 ≤ t → 0 ≤ p.k₁ * x t 1 / (p.a₁ + x t 1) := fun t ht =>
    (MathlibExt.Biology.Dynamics.MichaelisMenten.mmRate_nonneg_and_le p.k₁_pos.le p.a₁_pos
      (hEnn t ht)).1
  -- The coefficient `c = -g(E) m₁ T` of the linear equation `(m₁ T - 1)' = c (m₁ T - 1)`.
  set c : ℝ → ℝ := fun s => -(p.k₁ * x s 1 / (p.a₁ + x s 1) * p.m₁ * x s 0) with hc
  have hcc : ContinuousOn c (Ici 0) :=
    ((((continuousOn_const.mul (hcont 1)).div (continuousOn_const.add (hcont 1))
      fun s hs => (hden s hs).ne').mul continuousOn_const).mul (hcont 0)).neg
  have hw : ∀ t, 0 ≤ t →
      p.m₁ * x t 0 - 1 = (p.m₁ * T₀ - 1) * exp (∫ s in (0 : ℝ)..t, c s) := by
    intro t ht
    have h := Domains.Biology.Epidemiology.BehavioralFeedbackSIR.eq_mul_exp_integral_of_right
      (u := fun s => p.m₁ * x s 0 - 1) (k := c) (t₀ := 0) (T := t)
      (hcc.mono Icc_subset_Ici_self)
      ((continuousOn_const.mul ((hcont 0).mono Icc_subset_Ici_self)).sub continuousOn_const)
      (fun s hs => ?_) t ⟨ht, le_rfl⟩
    · simpa [hT0'] using h
    · refine ((((hTd s hs.1).const_mul p.m₁).sub_const 1).congr_deriv ?_).hasDerivWithinAt
      simp only [hc]
      ring
  have hTgt : ∀ t, 0 ≤ t → 1 < p.m₁ * x t 0 := fun t ht => by
    have h : 0 < p.m₁ * x t 0 - 1 := by rw [hw t ht]; positivity
    linarith
  -- `T` is antitone on `[0, ∞)`.
  have hanti : AntitoneOn (fun s => x s 0) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (hcont 0) ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact (hTd t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hTd t ht.le).deriv]
      have h1 : 1 - p.m₁ * x t 0 ≤ 0 := by linarith [hTgt t ht.le]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hg t ht.le) (hTnn t ht.le)) h1
  -- `∫₀ᵗ E ≤ (E₀ + r m₁ F₀ / α) / μ`.
  have hIE : ∀ t, 0 ≤ t → ∫ s in (0 : ℝ)..t, x s 1 ≤ (E₀ + p.r * p.m₁ * F₀ / p.α) / p.μ := by
    intro t ht
    have hsub : uIcc (0 : ℝ) t ⊆ Ici 0 := by
      rw [uIcc_of_le ht]
      exact Icc_subset_Ici_self
    have iE : IntervalIntegrable (fun s => x s 1) MeasureTheory.volume 0 t :=
      ((hcont 1).mono hsub).intervalIntegrable
    have iF : IntervalIntegrable (fun s => x s 2) MeasureTheory.volume 0 t :=
      ((hcont 2).mono hsub).intervalIntegrable
    have iTF : IntervalIntegrable (fun s => x s 0 * x s 2) MeasureTheory.volume 0 t :=
      (((hcont 0).mono hsub).mul ((hcont 2).mono hsub)).intervalIntegrable
    have hE_FTC : ∫ s in (0 : ℝ)..t, (p.r * x s 2 - p.μ * x s 1) = x t 1 - E₀ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hEd s (hsub hs))
        ((iF.const_mul _).sub (iE.const_mul _)), hE0']
    have iF' : IntervalIntegrable (fun s => -(p.α * (x s 0 * x s 2))) MeasureTheory.volume 0 t :=
      ((continuousOn_const.mul (((hcont 0).mono hsub).mul ((hcont 2).mono hsub))).neg
        ).intervalIntegrable
    have hF_FTC : ∫ s in (0 : ℝ)..t, -(p.α * (x s 0 * x s 2)) = x t 2 - F₀ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => x s 2)
        (fun s hs => (hFd s (hsub hs)).congr_deriv (by ring)) iF', hF0']
    rw [intervalIntegral.integral_sub (iF.const_mul _) (iE.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hE_FTC
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hF_FTC
    have hFle : ∫ s in (0 : ℝ)..t, x s 2 ≤ ∫ s in (0 : ℝ)..t, p.m₁ * (x s 0 * x s 2) :=
      intervalIntegral.integral_mono_on ht iF (iTF.const_mul _) fun s hs => by
        have h1 := hTgt s hs.1
        have h2 := hFnn s hs.1
        nlinarith
    rw [intervalIntegral.integral_const_mul] at hFle
    have hEt := hEnn t ht
    have hFt := hFnn t ht
    have hITF : ∫ s in (0 : ℝ)..t, x s 0 * x s 2 ≤ F₀ / p.α := by
      rw [le_div_iff₀ p.α_pos]
      linarith
    have hIF : ∫ s in (0 : ℝ)..t, x s 2 ≤ p.m₁ * (F₀ / p.α) :=
      hFle.trans (mul_le_mul_of_nonneg_left hITF hm.le)
    rw [le_div_iff₀ p.μ_pos]
    have h3 : p.r * ∫ s in (0 : ℝ)..t, x s 2 ≤ p.r * (p.m₁ * (F₀ / p.α)) :=
      mul_le_mul_of_nonneg_left hIF p.r_pos.le
    have h4 : p.r * (p.m₁ * (F₀ / p.α)) = p.r * p.m₁ * F₀ / p.α := by ring
    linarith
  -- `∫₀ᵗ c ≥ -κ ∫₀ᵗ E` with `κ = (k₁ / a₁) m₁ T₀`.
  set κ := p.k₁ / p.a₁ * p.m₁ * T₀ with hκ
  have hκnn : 0 ≤ κ := by
    have := p.k₁_pos
    have := p.a₁_pos
    positivity
  set CE := (E₀ + p.r * p.m₁ * F₀ / p.α) / p.μ
  have hcl : ∀ t, 0 ≤ t → -(κ * CE) ≤ ∫ s in (0 : ℝ)..t, c s := by
    intro t ht
    have hsub : uIcc (0 : ℝ) t ⊆ Ici 0 := by
      rw [uIcc_of_le ht]
      exact Icc_subset_Ici_self
    have iE : IntervalIntegrable (fun s => x s 1) MeasureTheory.volume 0 t :=
      ((hcont 1).mono hsub).intervalIntegrable
    have h1 : ∫ s in (0 : ℝ)..t, -κ * x s 1 ≤ ∫ s in (0 : ℝ)..t, c s :=
      intervalIntegral.integral_mono_on ht (iE.const_mul _) (hcc.mono hsub).intervalIntegrable
        fun s hs => by
          have hE := hEnn s hs.1
          have hT := hTle s hs.1
          have hT0 := hTnn s hs.1
          have hgle : p.k₁ * x s 1 / (p.a₁ + x s 1) ≤ p.k₁ / p.a₁ * x s 1 := by
            rw [div_le_iff₀ (hden s hs.1)]
            have ha := p.a₁_pos
            have hk := p.k₁_pos
            have h5 : 0 ≤ p.k₁ / p.a₁ * x s 1 * x s 1 := by positivity
            have h6 : p.k₁ / p.a₁ * x s 1 * p.a₁ = p.k₁ * x s 1 := by field_simp
            nlinarith
          have h7 : 0 ≤ p.k₁ / p.a₁ * x s 1 := by
            have := p.a₁_pos
            have := p.k₁_pos
            positivity
          have h8 : p.k₁ * x s 1 / (p.a₁ + x s 1) * p.m₁ * x s 0 ≤
              p.k₁ / p.a₁ * x s 1 * p.m₁ * T₀ := by
            have h9 := mul_le_mul_of_nonneg_right hgle (mul_nonneg hm.le hT0)
            have h10 := mul_le_mul_of_nonneg_left hT (mul_nonneg h7 hm.le)
            nlinarith
          simp only [hc, hκ]
          nlinarith
    rw [intervalIntegral.integral_const_mul] at h1
    have := hIE t ht
    nlinarith
  -- A uniform lower bound `T ≥ (1 + δ₀) / m₁`, then monotone convergence.
  set δ₀ := (p.m₁ * T₀ - 1) * exp (-(κ * CE))
  have hδ₀pos : 0 < δ₀ := mul_pos hw0 (exp_pos _)
  have hTlow : ∀ t, 0 ≤ t → (1 + δ₀) / p.m₁ ≤ x t 0 := by
    intro t ht
    have h : δ₀ ≤ p.m₁ * x t 0 - 1 := by
      rw [hw t ht]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (hcl t ht)) hw0.le
    rw [div_le_iff₀ hm]
    linarith
  set T' : ℝ → ℝ := fun s => x (max s 0) 0 with hT'
  have hT'anti : Antitone T' := fun a b hab =>
    hanti (mem_Ici.2 (le_max_right a 0)) (mem_Ici.2 (le_max_right b 0)) (max_le_max hab le_rfl)
  have hbdd : BddBelow (range T') :=
    ⟨(1 + δ₀) / p.m₁, by
      rintro _ ⟨s, rfl⟩
      exact hTlow _ (le_max_right _ _)⟩
  refine ⟨⨅ s, T' s, ?_, ?_⟩
  · calc 1 / p.m₁ < (1 + δ₀) / p.m₁ := by
          rw [div_lt_div_iff_of_pos_right hm]
          linarith
      _ ≤ ⨅ s, T' s := le_ciInf fun s => hTlow _ (le_max_right _ _)
  · refine (tendsto_atTop_ciInf hT'anti hbdd).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with s hs
    simp only [hT', max_eq_left hs]

/-- **Tumor–estrogen–fat model: well-posedness and bounds.** Let `p` be parameters of the model
(`k₁, a₁, m₁, r, μ, α`, all positive) and let the initial values `T₀, E₀, F₀` be non-negative.
Then:

* the model has a solution `(T, E, F)` (`IsSolution p T E F`) with `T(0) = T₀`, `E(0) = E₀` and
  `F(0) = F₀`, and any two such solutions agree on `[0, ∞)`;
* every such solution satisfies `T(t) ≥ 0`, `E(t) ≥ 0`, `F(t) ≥ 0`, `F(t) ≤ F₀` and
  `T(t) ≤ max(T₀, 1/m₁)` for all `t ≥ 0`, is bounded on `[0, ∞)`, and has
  `limsup_{t→∞} E(t) ≤ r F₀ / μ`;
* at every `t ≥ 0` with `T(t) > 1/m₁`, the derivative of `T` within `[0, ∞)` exceeds
  `k₁ T(t) (1 - m₁ T(t))`;
* if `T₀ > 1/m₁`, then `T(t)` converges to a limit `L > 1/m₁` as `t → ∞`, and
  `limsup_{t→∞} T(t) > 1/m₁`.

The upper limits are `Filter.limsup` along `Filter.atTop`.

Source: T. Akman, L. M. Arendt, J. Geisler, V. N. Kristensen, A. Frigessi and A. Köhn-Luque,
arXiv:2301.10553, Section 2.3: Proposition 1 (existence, uniqueness, non-negativity and
boundedness of the solution for non-negative initial values) and its proof (`F(t) ≤ F₀`, and
`limsup E ≤ r F₀ / μ`, (2.7)–(2.8)). The bound `T(t) ≤ max(T₀, 1/m₁)`, the failure of that proof's
inequality (2.5), `T' ≤ k₁ T (1 - m₁ T)`, where `T > 1/m₁`, and the convergence of `T` to a limit
above `1/m₁` when `T₀ > 1/m₁`, against the reading `limsup T ≤ 1/m₁` of its (2.6), are not stated
in the source; they follow by standard comparison and integrating-factor arguments. -/
theorem isSolution_spec {T₀ E₀ F₀ : ℝ} (hT₀ : 0 ≤ T₀) (hE₀ : 0 ≤ E₀) (hF₀ : 0 ≤ F₀) :
    (∃ T E F : ℝ → ℝ, IsSolution p T E F ∧ T 0 = T₀ ∧ E 0 = E₀ ∧ F 0 = F₀) ∧
    (∀ T E F T' E' F' : ℝ → ℝ, IsSolution p T E F → T 0 = T₀ → E 0 = E₀ → F 0 = F₀ →
      IsSolution p T' E' F' → T' 0 = T₀ → E' 0 = E₀ → F' 0 = F₀ →
      EqOn T T' (Ici 0) ∧ EqOn E E' (Ici 0) ∧ EqOn F F' (Ici 0)) ∧
    ∀ T E F : ℝ → ℝ, IsSolution p T E F → T 0 = T₀ → E 0 = E₀ → F 0 = F₀ →
      (∀ t, 0 ≤ t → 0 ≤ T t ∧ 0 ≤ E t ∧ 0 ≤ F t) ∧
      (∃ C, ∀ t, 0 ≤ t → T t ≤ C ∧ E t ≤ C ∧ F t ≤ C) ∧
      (∀ t, 0 ≤ t → F t ≤ F₀) ∧
      (∀ t, 0 ≤ t → T t ≤ max T₀ (1 / p.m₁)) ∧
      limsup E atTop ≤ p.r * F₀ / p.μ ∧
      (∀ t, 0 ≤ t → 1 / p.m₁ < T t →
        p.k₁ * T t * (1 - p.m₁ * T t) < derivWithin T (Ici 0) t) ∧
      (1 / p.m₁ < T₀ → (∃ L, 1 / p.m₁ < L ∧ Tendsto T atTop (𝓝 L)) ∧
        1 / p.m₁ < limsup T atTop) := by
  obtain ⟨x, hx0, hxbox, hx⟩ := exists_box_solution p hT₀ hE₀ hF₀
  -- Every solution with these initial values agrees with `x` on `[0, ∞)`.
  have hagree : ∀ T E F : ℝ → ℝ, IsSolution p T E F → T 0 = T₀ → E 0 = E₀ → F 0 = F₀ →
      ∀ t, 0 ≤ t → T t = x t 0 ∧ E t = x t 1 ∧ F t = x t 2 := by
    intro T E F h hT hE hF t ht
    have heq := eqOn_of_box p hxbox hx (fun s hs => h.hasDerivWithinAt_pack p hs)
      (by simp [hx0, hT, hE, hF]) (mem_Ici.2 ht)
    exact ⟨by simpa using congrFun heq 0, by simpa using congrFun heq 1,
      by simpa using congrFun heq 2⟩
  refine ⟨⟨fun t => x t 0, fun t => x t 1, fun t => x t 2, isSolution_of_hasDerivAt p hx,
    by simp [hx0], by simp [hx0], by simp [hx0]⟩, ?_, ?_⟩
  · intro T E F T' E' F' h hT hE hF h' hT' hE' hF'
    have a := hagree T E F h hT hE hF
    have a' := hagree T' E' F' h' hT' hE' hF'
    exact ⟨fun t ht => (a t ht).1.trans (a' t ht).1.symm,
      fun t ht => (a t ht).2.1.trans (a' t ht).2.1.symm,
      fun t ht => (a t ht).2.2.trans (a' t ht).2.2.symm⟩
  intro T E F h hT hE hF
  have hag := hagree T E F h hT hE hF
  refine ⟨fun t ht => ?_, ⟨max (max T₀ (1 / p.m₁)) (max (max E₀ (p.r * F₀ / p.μ)) F₀),
    fun t ht => ?_⟩, fun t ht => ?_, fun t ht => ?_, ?_, fun t ht hTt => ?_, fun hT₀' => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hag t ht
    obtain ⟨b0, -, b1, -, b2, -⟩ := box_bounds p hxbox ht
    exact ⟨h1 ▸ b0, h2 ▸ b1, h3 ▸ b2⟩
  · obtain ⟨h1, h2, h3⟩ := hag t ht
    obtain ⟨-, b0, -, b1, -, b2⟩ := box_bounds p hxbox ht
    rw [h1, h2, h3]
    exact ⟨le_max_of_le_left b0, le_max_of_le_right (le_max_of_le_left b1),
      le_max_of_le_right (le_max_of_le_right b2)⟩
  · rw [(hag t ht).2.2]
    exact (box_bounds p hxbox ht).2.2.2.2.2
  · rw [(hag t ht).1]
    exact (box_bounds p hxbox ht).2.1
  · rw [limsup_congr (eventually_atTop.2 ⟨0, fun t ht => (hag t ht).2.1⟩)]
    exact limsup_estrogen_le p hF₀ hxbox hx
  · rw [(h.deriv_tumor t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)]
    have hEt : 0 ≤ E t := (hag t ht).2.1 ▸ (box_bounds p hxbox ht).2.2.1
    have hTpos : 0 < T t := lt_trans (one_div_pos.2 p.m₁_pos) hTt
    have hneg : T t * (1 - p.m₁ * T t) < 0 := by
      rw [div_lt_iff₀ p.m₁_pos] at hTt
      exact mul_neg_of_pos_of_neg hTpos (by linarith)
    have hgk : p.k₁ * E t / (p.a₁ + E t) < p.k₁ :=
      MathlibExt.Biology.Dynamics.MichaelisMenten.mmRate_lt p.k₁_pos p.a₁_pos hEt
    calc p.k₁ * T t * (1 - p.m₁ * T t) = p.k₁ * (T t * (1 - p.m₁ * T t)) := by ring
      _ < p.k₁ * E t / (p.a₁ + E t) * (T t * (1 - p.m₁ * T t)) :=
        mul_lt_mul_of_neg_right hgk hneg
      _ = p.k₁ * E t / (p.a₁ + E t) * T t * (1 - p.m₁ * T t) := by ring
  · obtain ⟨L, hL, hTL⟩ := tendsto_tumor p hT₀' hx0 hxbox hx
    have hT : Tendsto T atTop (𝓝 L) :=
      hTL.congr' (eventually_atTop.2 ⟨0, fun t ht => (hag t ht).1.symm⟩)
    exact ⟨⟨L, hL, hT⟩, hT.limsup_eq ▸ hL⟩

end Domains.Biology.CancerGenomics.TumorEstrogenFat
