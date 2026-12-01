/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.LogisticRegression
public import MathlibExt.Combinatorics.Graph.ArcNetworkLaplacian
public import MathlibExt.Combinatorics.EndpointMapMultigraph.Conductance
import MathlibExt.Analysis.Convex.FirstOrderCondition
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Entry condition for graph-regularized logistic regression

Zhang et al., *Molecular pathway identification using biological network-regularized
logistic models* (2013), [Methods, equations (2)–(4) and Lemma 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC4046566/).
Each undirected edge is listed once with an arbitrary orientation. Both endpoints are scaled
by their own square root degree, as required by the normalized Laplacian in (2). We use zero
rows at isolated vertices. In the Logit-Lapnet mixture, `λ ≥ 0` and `0 ≤ α ≤ 1`; the L1 and
graph coefficients are `λ * α` and `λ * (1 - α)`, respectively. The loss is summed, not averaged,
and there is no free intercept. The zero-fit criterion concerns global minimizers, not a solver.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.LogitLapnet

open Matrix Filter Set
open scoped Topology NNReal
open MathlibExt.Combinatorics.Graph LogisticRegression

/-- A weighted edge list on the coefficient coordinates. Parallel edges add their weights;
zero weights are harmless. Each endpoint of a loop counts once toward its degree. -/
structure Network (p k : ℕ) where
  tail : Fin k → Fin p
  head : Fin k → Fin p
  weight : Fin k → ℝ≥0

variable {n p k : ℕ} (G : Network p k)

-- Keep the bundled graph readable without introducing a second public degree definition.
local notation "deg(" G ")" => EndpointMapMultigraph.weightedDegree (Network.tail G)
  (Network.head G) (fun e => (Network.weight G e : ℝ))

/-- The normalized Laplacian energy: a weighted sum of squared differences. An isolated
coordinate contributes nothing; division by its zero square root degree is totalized to zero. -/
noncomputable def Network.normalizedEnergy (β : Fin p → ℝ) : ℝ :=
  ∑ e, (G.weight e : ℝ) *
    (β (G.head e) / √(deg(G) (G.head e)) - β (G.tail e) / √(deg(G) (G.tail e))) ^ 2

/-- The edge formula is the quadratic form of the incidence Laplacian on degree-scaled
coefficients, i.e. the normalized congruence of the weighted graph Laplacian. -/
theorem Network.normalizedEnergy_eq_quadratic (β : Fin p → ℝ) :
    let z := fun v => β v / √(deg(G) v)
    let B := ArcNetwork.incidenceMatrix G.tail G.head
    G.normalizedEnergy β = z ⬝ᵥ ((B * diagonal (fun e => (G.weight e : ℝ)) * Bᵀ) *ᵥ z) :=
  (ArcNetworkLaplacian.dotProduct_weightedLaplacian_mulVec G.tail G.head
    (fun e => (G.weight e : ℝ)) (fun v => β v / √(deg(G) v))).symm

private theorem degree_sum_sq (z : Fin p → ℝ) :
    ∑ v, deg(G) v * (z v) ^ 2 =
      ∑ e, (G.weight e : ℝ) * ((z (G.tail e)) ^ 2 + (z (G.head e)) ^ 2) := by
  simp only [EndpointMapMultigraph.weightedDegree, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1 with e
  simp [mul_add, mul_ite, add_mul, ite_mul, Finset.sum_add_distrib]

/-- In the degree-minus-adjacency expansion the degree term counts only positive-degree
vertices. Without isolates it is the squared norm term in equation (2). Each edge contributes
twice to the adjacency term; for a loop this cancels its contribution to the degree term. -/
theorem Network.normalizedEnergy_eq_diagonal_sub (β : Fin p → ℝ) :
    G.normalizedEnergy β = (∑ v, if deg(G) v = 0 then 0 else β v ^ 2) -
      2 * ∑ e, (G.weight e : ℝ) * (β (G.tail e) / √(deg(G) (G.tail e))) *
        (β (G.head e) / √(deg(G) (G.head e))) := by
  let z := fun v => β v / √(deg(G) v)
  have hd (v : Fin p) : 0 ≤ deg(G) v :=
    EndpointMapMultigraph.weightedDegree_nonneg G.tail G.head (fun e => (G.weight e).coe_nonneg) v
  have diag (v : Fin p) : (if deg(G) v = 0 then 0 else β v ^ 2) = deg(G) v * (z v) ^ 2 := by
    by_cases hv : deg(G) v = 0
    · simp [hv]
    · simp only [hv, ↓reduceIte, z, div_pow, Real.sq_sqrt (hd v)]
      field_simp
  simp_rw [diag]
  rw [degree_sum_sq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ => by dsimp [z]; ring

/-- Zero graph energy means that degree-scaled coefficients agree on each connected component
of the positive-weight edges. This leaves isolated coefficients unconstrained. -/
theorem Network.normalizedEnergy_eq_zero_iff (β : Fin p → ℝ) :
    G.normalizedEnergy β = 0 ↔ ∀ u v, (ArcNetworkLaplacian.positiveArcGraph G.tail G.head
      (fun e => (G.weight e : ℝ))).Reachable u v → β u / √(deg(G) u) = β v / √(deg(G) v) := by
  let z := fun v => β v / √(deg(G) v)
  constructor
  · exact ArcNetworkLaplacian.eq_of_energy_eq_zero G.tail G.head (fun e => (G.weight e : ℝ))
      (fun e => (G.weight e).coe_nonneg) z
  · intro h
    rw [G.normalizedEnergy_eq_quadratic]
    have hz := (ArcNetworkLaplacian.weightedLaplacian_mulVec_eq_zero_iff G.tail G.head
      (fun e => (G.weight e : ℝ)) (fun e => (G.weight e).coe_nonneg) z).mpr h
    exact (congrArg (z ⬝ᵥ ·) hz).trans (dotProduct_zero _)

/-- Graph-regularized summed logistic loss with independent real coefficients `a` and `b`.
The Logit-Lapnet mixture takes `λ ≥ 0`, `0 ≤ α ≤ 1`, `a = λ * α` and `b = λ * (1 - α)`. -/
noncomputable def objective (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (a b : ℝ) (β : Fin p → ℝ) : ℝ :=
  logisticNLL X y β + a * ∑ j, |β j| + b * G.normalizedEnergy β

private noncomputable def contrast (e : Fin k) : (Fin p → ℝ) →L[ℝ] ℝ :=
  (√(deg(G) (G.head e)))⁻¹ • ContinuousLinearMap.proj (G.head e) -
  (√(deg(G) (G.tail e)))⁻¹ • ContinuousLinearMap.proj (G.tail e)

private theorem normalizedEnergy_contrast (x : Fin p → ℝ) :
    G.normalizedEnergy x = ∑ e, (G.weight e : ℝ) * (contrast G e x) ^ 2 := by
  simp [Network.normalizedEnergy, contrast, div_eq_inv_mul]

/-- At the origin the normalized graph penalty has zero derivative, even for singular graphs. -/
theorem Network.hasFDerivAt_normalizedEnergy_zero :
    HasFDerivAt G.normalizedEnergy (0 : (Fin p → ℝ) →L[ℝ] ℝ) 0 := by
  simp_rw [funext (normalizedEnergy_contrast G)]
  have term (e : Fin k) : HasFDerivAt (fun x => (G.weight e : ℝ) * (contrast G e x) ^ 2)
      (0 : (Fin p → ℝ) →L[ℝ] ℝ) 0 := by
    simpa using (((contrast G e).hasFDerivAt (x := 0)).pow 2).const_mul (G.weight e : ℝ)
  simpa using (HasFDerivAt.fun_sum fun e (_ : e ∈ Finset.univ) => term e)

/-- A nonnegative mixture of the normalized edge energy, coordinatewise absolute values and
logistic loss is convex. No positive definiteness is needed. -/
theorem convexOn_objective (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : ConvexOn ℝ univ (objective G X y a b) := by
  have hE : ConvexOn ℝ univ G.normalizedEnergy := by
    refine ⟨convex_univ, fun {x} _ {z} _ {r s} hr hs hrs => ?_⟩
    simp only [normalizedEnergy_contrast, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    have h := (Even.convexOn_pow (𝕜 := ℝ) even_two).2 (mem_univ (contrast G e x))
      (mem_univ (contrast G e z)) hr hs hrs
    simpa only [map_add, map_smul, smul_eq_mul, mul_add, mul_left_comm (G.weight e : ℝ)] using
      mul_le_mul_of_nonneg_left h (G.weight e).coe_nonneg
  have hA : ConvexOn ℝ univ (fun x : Fin p → ℝ => ∑ j, |x j|) := by
    refine ⟨convex_univ, fun {x} _ {z} _ {r s} hr hs _ => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by
      simpa [abs_mul, abs_of_nonneg hr, abs_of_nonneg hs] using abs_add_le (r * x j) (s * z j)
  exact ((convexOn_logisticNLL X y).add (hA.smul ha)).add (hE.smul hb)

/-- The logistic score at the origin, in the summed likelihood convention. It is the negative
of the gradient of the loss. -/
noncomputable def nullScore (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : Fin p → ℝ :=
  Xᵀ *ᵥ (fun i => y i - 1 / 2)

/-- For any real graph coefficient `b`, the smooth part at zero has Fréchet derivative
minus the null-score functional: the quadratic term contributes zero. -/
theorem hasFDerivAt_smooth_zero (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (b : ℝ) :
    HasFDerivAt (fun x => logisticNLL X y x + b * G.normalizedEnergy x)
      (-Real.dotL (nullScore X y)) 0 := by
  have h := (GLM.hasFDerivAt_logisticLogLik X 0 y 0).neg
  have he : logisticNLL X y = -GLM.logisticLogLik X 0 y :=
    funext (logisticNLL_eq_neg_logisticLogLik X y)
  have hN : HasFDerivAt (logisticNLL X y) (-Real.dotL (nullScore X y)) 0 := by
    rw [he]
    simpa [nullScore, GLM.glmPredictor, Function.comp_def, Pi.sub_def, Real.sigmoid,
      one_add_one_eq_two] using h
  simpa only [smul_zero, add_zero] using
    hN.fun_add (G.hasFDerivAt_normalizedEnergy_zero.const_mul b)

/-- Euclidean gradient of the smooth part at zero: minus the summed null score. The L1 term
is excluded because it need not be differentiable there. -/
theorem hasGradientAt_smooth_zero (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (b : ℝ) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin p) =>
      logisticNLL X y x.ofLp + b * G.normalizedEnergy x.ofLp)
      (WithLp.toLp 2 (-nullScore X y)) 0 := by
  have hd := hasFDerivAt_smooth_zero G X y b
  have hneg : Real.dotL (-nullScore X y) = -Real.dotL (nullScore X y) := by
    ext v
    simp
  rw [← hneg] at hd
  simpa using Real.hasGradientAt_ofLp hd

private theorem score_le_penalty_on_ray (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {a b : ℝ} (h : IsMinOn (objective G X y a b) univ 0) (v : Fin p → ℝ) :
    v ⬝ᵥ nullScore X y ≤ a * ∑ j, |v j| := by
  let f := fun x => logisticNLL X y x + b * G.normalizedEnergy x
  let c := a * ∑ j, |v j|
  have path : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hs : HasDerivAt (fun t : ℝ => f (t • v)) (-(v ⬝ᵥ nullScore X y)) 0 := by
    have hd : HasFDerivAt f (-Real.dotL (nullScore X y)) ((0 : ℝ) • v) := by
      simpa [f] using hasFDerivAt_smooth_zero G X y b
    simpa [Function.comp_def] using hd.comp_hasDerivAt 0 path
  have hd := hs.add ((hasDerivAt_id (0 : ℝ)).mul_const c)
  have ht := hd.tendsto_slope_zero_right
  have hnon : 0 ≤ -(v ⬝ᵥ nullScore X y) + 1 * c := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t htpos
    have hpos : 0 ≤ t := le_of_lt (show 0 < t from htpos)
    have hh := (isMinOn_iff.mp h) (t • v) (mem_univ _)
    simp only [objective, Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero,
      add_zero, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hpos, ← Finset.mul_sum] at hh
    simp only [Pi.add_apply, id_eq, zero_add, zero_smul, zero_mul, add_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hpos) (by dsimp [f, c]; linarith only [hh])
  linarith only [hnon]

/-- If the graph coefficient `b` is nonnegative, zero is a global minimizer exactly when
every absolute null score is at most the L1 coefficient `a`. Equality is included; at `a = 0`
the score must vanish. -/
theorem isMinOn_zero_iff (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) {a b : ℝ}
    (hb : 0 ≤ b) : IsMinOn (objective G X y a b) univ 0 ↔ ∀ j, |nullScore X y j| ≤ a := by
  constructor
  · intro h j
    have pos := score_le_penalty_on_ray G X y h (Pi.single j 1)
    have neg := score_le_penalty_on_ray G X y h (-Pi.single j 1)
    have hp : nullScore X y j ≤ a := by
      simpa [dotProduct, Pi.single_apply, apply_ite abs] using pos
    have hn : -nullScore X y j ≤ a := by
      simpa [dotProduct, Pi.single_apply, apply_ite abs] using neg
    exact abs_le.mpr ⟨by linarith, hp⟩
  · intro h
    apply isMinOn_iff.mpr
    intro x _
    have hc := convexOn_objective G X y (a := 0) le_rfl hb
    have hc' : ConvexOn ℝ univ (fun z => logisticNLL X y z + b * G.normalizedEnergy z) := by
      exact hc.congr fun z _ => by simp [objective]
    have ht := MathlibExt.Analysis.Convex.FirstOrderCondition.add_fderiv_le_of_convexOn hc'
      (mem_univ 0) (mem_univ x) (hasFDerivAt_smooth_zero G X y b)
    simp only [sub_zero, neg_apply, Real.dotL_apply] at ht
    have hbound : x ⬝ᵥ nullScore X y ≤ a * ∑ j, |x j| := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      calc x j * nullScore X y j ≤ |x j * nullScore X y j| := le_abs_self _
        _ = |nullScore X y j| * |x j| := by rw [abs_mul, mul_comm]
        _ ≤ a * |x j| := mul_le_mul_of_nonneg_right (h j) (abs_nonneg _)
    simp only [objective, Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero, add_zero]
    linarith only [ht, hbound]

/-- For `λ ≥ 0` and `0 < α ≤ 1`, zero minimizes the Logit-Lapnet objective exactly when
`λ` is at least the sup norm of the summed score divided by `α`. At `α = 0`, use the
division-free criterion `isMinOn_zero_iff`. -/
theorem isMinOn_zero_iff_threshold (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {lam α : ℝ} (hlam : 0 ≤ lam) (hα : 0 < α) (hα' : α ≤ 1) :
    IsMinOn (objective G X y (lam * α) (lam * (1 - α))) univ 0 ↔ ‖nullScore X y‖ / α ≤ lam := by
  rw [isMinOn_zero_iff G X y (mul_nonneg hlam (sub_nonneg.mpr hα')), div_le_iff₀ hα,
    pi_norm_le_iff_of_nonneg (mul_nonneg hlam hα.le)]
  simp only [Real.norm_eq_abs]

/-- For `α > 0`, dividing the score's triangle inequality by `α` gives the upper bound in
Lemma 2. The bound need not be tight. -/
theorem threshold_le_triangle (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {α : ℝ} (hα : 0 < α) : ‖nullScore X y‖ / α ≤
      (2 * ‖Xᵀ *ᵥ y‖ + ‖Xᵀ *ᵥ (1 : Fin n → ℝ)‖) / (2 * α) := by
  have h : nullScore X y = Xᵀ *ᵥ y - (1 / 2 : ℝ) • (Xᵀ *ᵥ (1 : Fin n → ℝ)) := by
    rw [nullScore, ← mulVec_smul, ← mulVec_sub]
    apply congrArg (Xᵀ.mulVec)
    ext i
    simp
  rw [h, div_le_div_iff₀ hα (by positivity)]
  have ht := norm_sub_le (Xᵀ *ᵥ y) ((1 / 2 : ℝ) • (Xᵀ *ᵥ (1 : Fin n → ℝ)))
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))] at ht
  nlinarith [mul_le_mul_of_nonneg_right ht hα.le]

/-- For binary responses, positive L1 coefficient `a` and nonnegative graph coefficient `b`,
the objective tends to infinity outside compact sets. No rank or connectivity assumption is
needed: the loss and graph term are nonnegative, and the L1 term grows with the norm. -/
theorem tendsto_objective_cocompact (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (hy : ∀ i, y i = 0 ∨ y i = 1) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Tendsto (objective G X y a b) (cocompact _) atTop := by
  have hd := (tendsto_norm_cocompact_atTop (E := Fin p → ℝ)).const_mul_atTop ha
  apply tendsto_atTop_mono (f := fun x : Fin p → ℝ => a * ‖x‖) _ hd
  intro x
  have hn : 0 ≤ logisticNLL X y x := by
    rw [logisticNLL_eq_sum_margin_loss X y hy]
    exact Finset.sum_nonneg fun i _ => Real.log_nonneg (le_add_of_nonneg_right (Real.exp_nonneg _))
  have he : 0 ≤ G.normalizedEnergy x :=
    Finset.sum_nonneg fun e _ => mul_nonneg (G.weight e).coe_nonneg (sq_nonneg _)
  have hl : ‖x‖ ≤ ∑ j, |x j| := by
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg (x j))).mpr
    intro j
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun i _ => abs_nonneg (x i)) (Finset.mem_univ j)
  unfold objective
  linarith [mul_le_mul_of_nonneg_left hl ha.le, mul_nonneg hb he]

/-- The fully penalized objective on a binary sample attains a global minimum if the L1
coefficient `a` is positive and the graph coefficient `b` is nonnegative. Positive graph
weight alone does not suffice. -/
theorem exists_isMinOn_objective (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (hy : ∀ i, y i = 0 ∨ y i = 1) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ x, IsMinOn (objective G X y a b) univ x := by
  have hN : Continuous (logisticNLL X y) := by
    have h : logisticNLL X y = -GLM.logisticLogLik X 0 y :=
      funext (logisticNLL_eq_neg_logisticLogLik X y)
    rw [h]
    exact (continuous_iff_continuousAt.mpr fun x =>
      (GLM.hasFDerivAt_logisticLogLik X 0 y x).continuousAt).neg
  have hc : Continuous (objective G X y a b) := by
    unfold objective
    simp_rw [normalizedEnergy_contrast]
    fun_prop
  obtain ⟨x, hx⟩ := hc.exists_forall_le (tendsto_objective_cocompact G X y hy ha hb)
  exact ⟨x, isMinOn_iff.mpr fun z _ => hx z⟩

end MathlibExt.Probability.Statistics.LogitLapnet
