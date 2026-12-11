/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Analysis.ODE.LinearizedStability
public import MathlibExt.LinearAlgebra.Matrix.MetzlerDecayCertificate
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import MathlibExt.Analysis.Normed.Algebra.TrotterProductFormula

/-!
# Synchronous coupling of randomly switched population flows

The norm uses one common inner product in all environments. The pathwise estimate involves
an occupation integral. Its exponential moment, not the exponential of its expectation, is
computed by the tilted transition matrix. These give different notions of contraction.
-/

@[expose] public section

open Filter Topology Set MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal InnerProductSpace

namespace MarkovSwitchedODE

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A path starting at `x` is continuous on nonnegative time and has right derivative
`V (I t) (X t)` at each `t ≥ 0`. The right derivative uses the new field at a switching time.

Sources: Cloez, Dessalles, Genadot, Malrieu, Marguet and Yvinec, *Probabilistic and Piecewise
Deterministic Models in Biology*, arXiv:1706.09163v1, §1, (1.1). -/
def IsTrajectory (V : ι → E → E) (I : ℝ → ι) (x : E) (X : ℝ → E) : Prop :=
  X 0 = x ∧ ContinuousOn X (Ici 0) ∧
    ∀ t, 0 ≤ t → HasDerivWithinAt X (V (I t) (X t)) (Ici t) t

private theorem intervalIntegrable_bounded {f : ℝ → ℝ} (hm : Measurable f)
    {B : ℝ} (hb : ∀ s, ‖f s‖ ≤ B) (a b : ℝ) : IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.mpr (.of_bound (measure_Ioc_lt_top) hm.aestronglyMeasurable B
    (.of_forall hb))

/-- On a finite set of environments, let `I` be a measurable path locally constant to the
right at every nonnegative time. Suppose that in every environment and for all `u,v`,
`⟪u-v,Vᵢ(u)-Vᵢ(v)⟫ ≤ -ρᵢ ‖u-v‖²`. For two continuous trajectories starting at `x,y`
with the prescribed right derivatives under the same `I`, their distance at `t ≥ 0` is at
most `exp(-∫₀ᵗ ρ(Iₛ) ds) ‖x-y‖`. Rates need not be nonnegative.

Sources: Cloez et al., arXiv:1706.09163v1, §1.3, (1.5); the integrated norm estimate
is derived here by applying an integrating factor to the squared distance. -/
theorem synchronous_distance_le [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {V : ι → E → E} {ρ : ι → ℝ} {I : ℝ → ι} (hm : Measurable I)
    (hr : ∀ s, 0 ≤ s → ∀ᶠ u in 𝓝[≥] s, I u = I s)
    (hV : ∀ i u v, ⟪u - v, V i u - V i v⟫_ℝ ≤ -ρ i * ‖u - v‖ ^ 2)
    {x y : E} {X Y : ℝ → E} (hX : IsTrajectory V I x X) (hY : IsTrajectory V I y Y)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖X t - Y t‖ ≤ Real.exp (-(∫ s in 0..t, ρ (I s))) * ‖x - y‖ := by
  let := Fintype.ofFinite ι
  let A (s : ℝ) := ∫ u in 0..s, ρ (I u)
  have hm' : Measurable fun s => ρ (I s) := (measurable_of_finite ρ).comp hm
  have hi := intervalIntegrable_bounded hm' (B := ∑ i, ‖ρ i‖) (fun s =>
    Finset.single_le_sum (fun i _ => norm_nonneg (ρ i)) (Finset.mem_univ (I s)))
  have hA : Continuous A := intervalIntegral.continuous_primitive hi 0
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt A (ρ (I s)) (Ici s) s := by
    apply intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi s) (hi 0 s)
      hm'.aestronglyMeasurable.stronglyMeasurableAtFilter
    exact (continuousWithinAt_const.congr_of_eventuallyEq
      ((hr s hs).mono fun _ h => congrArg ρ h) rfl).mono Ioi_subset_Ici_self
  let G (s : ℝ) := Real.exp (2 * A s) * ‖X s - Y s‖ ^ 2
  have hG : ContinuousOn G (Icc 0 t) := (hA.continuousOn.const_mul 2).rexp.mul
    (((hX.2.1.sub hY.2.1).mono Icc_subset_Ici_self).norm.pow 2)
  let D (s : ℝ) := Real.exp (2 * A s) * (2 * ρ (I s)) * ‖X s - Y s‖ ^ 2 +
    Real.exp (2 * A s) * (2 * ⟪X s - Y s, V (I s) (X s) - V (I s) (Y s)⟫_ℝ)
  have hD (s : ℝ) (hs : s ∈ Ico 0 t) : HasDerivWithinAt G (D s) (Ici s) s := by
    exact (((hd s hs.1).const_mul 2).exp.mul ((hX.2.2 s hs.1).sub (hY.2.2 s hs.1)).norm_sq)
  have hle (s : ℝ) (_ : s ∈ Ico 0 t) : D s ≤ 0 := by
    dsimp [D]
    nlinarith [mul_le_mul_of_nonneg_left (hV (I s) (X s) (Y s)) (Real.exp_pos (2 * A s)).le]
  have h := image_le_of_deriv_right_le_deriv_boundary hG hD (B := fun _ => G 0)
    (B' := fun _ => 0) le_rfl continuousOn_const (fun s _ => hasDerivWithinAt_const s _ _) hle
    (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
  change Real.exp (2 * A t) * ‖X t - Y t‖ ^ 2 ≤ G 0 at h
  simp only [G, A, intervalIntegral.integral_same, mul_zero, Real.exp_zero, one_mul,
    hX.1, hY.1] at h
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mp
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add, ← neg_add, ← two_mul, Real.exp_neg,
    ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h

variable {ι : Type*}

private theorem path_right (Q : Matrix ι ι ℝ) (i : ι) (ω : ℕ → (ι → ι) × ℝ) (s : ℝ) :
    ∀ᶠ u in 𝓝[≥] s, ctmcPath Q i ω u.toNNReal = ctmcPath Q i ω s.toNNReal := by
  classical
  by_cases h : ∃ n, ENNReal.ofReal s < ctmcJumpTime Q i ω (n + 1)
  · have he : ∀ᶠ u in 𝓝[≥] s, ENNReal.ofReal u < ctmcJumpTime Q i ω (Nat.find h + 1) :=
      (ENNReal.continuous_ofReal.continuousAt.eventually_lt continuousAt_const
        (Nat.find_spec h)).filter_mono nhdsWithin_le_nhds
    filter_upwards [he, self_mem_nhdsWithin] with u hu hsu
    have hu' : ∃ n, ENNReal.ofReal u < ctmcJumpTime Q i ω (n + 1) := ⟨_, hu⟩
    have heq : Nat.find hu' = Nat.find h := le_antisymm (Nat.find_min' hu' hu)
      (Nat.find_min' h ((ENNReal.ofReal_le_ofReal hsu).trans_lt (Nat.find_spec hu')))
    simp only [ENNReal.ofReal] at h hu' heq
    simp only [ctmcPath, dite_eq_left hu', dite_eq_left h, heq]
  · filter_upwards [self_mem_nhdsWithin] with u hsu
    have hu : ¬ ∃ n, ENNReal.ofReal u < ctmcJumpTime Q i ω (n + 1) :=
      fun ⟨n, hn⟩ => h ⟨n, (ENNReal.ofReal_le_ofReal hsu).trans_lt hn⟩
    simp only [ENNReal.ofReal] at hu h
    simp only [ctmcPath, dite_eq_right hu, dite_eq_right h]

private theorem mesh_limit {f : ℝ → ℝ} (hm : Measurable f) {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B)
    (hr : ∀ s, 0 ≤ s → ContinuousWithinAt f (Ici s) s) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => (t / n) * ∑ k : Fin n, f (((k : ℝ) + 1) * (t / n))) atTop
      (𝓝 (∫ s in 0..t, f s)) := by
  let h (n : ℕ) := t / n
  let R (n : ℕ) (s : ℝ) := (⌈s / h n⌉₊ : ℝ) * h n
  have hR (n : ℕ) : Measurable (R n) :=
    ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (measurable_id.div_const (h n)).nat_ceil).mul_const _
  have h0 : Tendsto h atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat t
  have hor (n : ℕ) (hn : 0 < n) (s : ℝ) (hs : 0 ≤ s) : s ≤ R n s ∧ R n s ≤ s + h n := by
    have hp : 0 < h n := div_pos ht (Nat.cast_pos.mpr hn)
    constructor
    · exact (div_le_iff₀ hp).mp (Nat.le_ceil _)
    · have := (mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hs hp.le)) hp)
      simpa [R, add_mul, div_mul_cancel₀ _ hp.ne'] using this.le
  have hlim := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 t))
    (F := fun n s => f (R n s)) (f := f) (fun _ => B)
    (fun n => (hm.comp (hR n)).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall fun s => hb _) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have he := (eventually_gt_atTop 0).mono (fun n hn => hor n hn s hs.1.le)
      apply (hr s hs.1.le).tendsto.comp
      exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds (by simpa using h0.const_add s) (he.mono fun _ h => h.1)
        (he.mono fun _ h => h.2), he.mono fun _ h => h.1⟩)
  rw [intervalIntegral.integral_of_le ht.le]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < h n := div_pos ht (Nat.cast_pos.mpr hn)
  have H := intervalIntegral.sum_integral_adjacent_intervals (n := n) (a := fun k => k * h n)
    (f := fun s => f (R n s)) (μ := volume) (fun k _ => intervalIntegrable_bounded
      (hm.comp (hR n)) (fun s => hb _) _ _)
  have hend : (n : ℝ) * h n = t := by dsimp [h]; field_simp
  simp only [Nat.cast_zero, zero_mul, hend, intervalIntegral.integral_of_le ht.le] at H
  rw [← H, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hab : (k.val : ℝ) * h n ≤ ((k.val + 1 : ℕ) : ℝ) * h n := by gcongr; omega
  calc
    _ = ∫ _ in (k.val : ℝ) * h n..((k.val + 1 : ℕ) : ℝ) * h n,
        f (((k : ℝ) + 1) * h n) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hab
      intro s hs
      have hc : ⌈s / h n⌉₊ = k.val + 1 := (Nat.ceil_eq_iff (Nat.succ_ne_zero _)).mpr ⟨by
        simpa using (lt_div_iff₀ hp).mpr hs.1, (div_le_iff₀ hp).mpr hs.2.le⟩
      simp [R, hc]
    _ = _ := by rw [intervalIntegral.integral_const]; push_cast; dsimp [h]; ring

variable [Fintype ι] [DecidableEq ι]

private theorem path_sum (A : Matrix ι ι ℝ) (i : ι) (n : ℕ) :
    ∑ j : Fin n → ι, ∏ k, A ((Fin.cons i j : Fin (n + 1) → ι) k.castSucc) (j k) =
      (A ^ n *ᵥ 1) i := by
  classical
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ι)).sum_comp, Fintype.sum_prod_type,
      pow_succ', ← Matrix.mulVec_mulVec]
    change _ = ∑ j, A i j * (A ^ n *ᵥ 1) j
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fin.prod_univ_succ]; simp [Fin.consEquiv_apply]

variable [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

private theorem mesh_expectation {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) (i : ι)
    (a : ι → ℝ) (δ : ℝ≥0) (n : ℕ) :
    (∫ ω, Real.exp ((δ : ℝ) * ∑ k : Fin n,
      a (ctmcPath Q i ω ((k.val + 1 : ℕ) • δ))) ∂ctmcInputMeasure hQ) =
      ((ctmcTransition Q δ * ctmcTransition (Matrix.diagonal a) δ) ^ n *ᵥ 1) i := by
  classical
  let S (ω : ℕ → (ι → ι) × ℝ) (k : Fin n) := ctmcPath Q i ω ((k.val + 1 : ℕ) • δ)
  let w (v : Fin n → ι) := Real.exp ((δ : ℝ) * ∑ k, a (v k))
  have hS : Measurable S := Measurable.of_eval fun k => measurable_ctmcPath i _
  have he (v : Fin n → ι) : ((ctmcInputMeasure hQ).map S).real {v} =
      ∏ k, ctmcTransition Q δ ((Fin.cons i v : Fin (n + 1) → ι) k.castSucc) (v k) := by
    rw [map_measureReal_apply hS (measurableSet_singleton v)]
    convert hQ.ctmcInputMeasure_real_ctmcPath_fdd i (fun _ : Fin n => δ) v using 2
    ext ω
    simp [S, funext_iff, Fin.card_Iic]
  change (∫ ω, w (S ω) ∂_) = _
  rw [← integral_map hS.aemeasurable (measurable_of_finite w).aestronglyMeasurable,
    integral_fintype .of_finite, ← path_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [he, smul_eq_mul]
  simp only [w, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  simp [ctmcTransition, ← Matrix.diagonal_smul, Matrix.exp_diagonal, Matrix.mul_diagonal,
    Pi.exp_def, ← Real.exp_eq_exp_ℝ]

/-- For a finite chain with conservative rate matrix `Q`, started at `i`, any real potential
`a` and any `t ≥ 0`, the expected exponential of the occupation integral `∫₀ᵗ a(Iₛ) ds` is
the `i`th entry of `exp(t (Q + diag a)) 1`. The expectation is under the jump-chain and
exponential holding-time construction, not an assumed solution of a backward equation.

Sources: Cloez et al., arXiv:1706.09163v1, §1.1, proof of Lemma 1.1, for an irreducible
chain with deterministic initial environment and the moment parameter absorbed into `a`.
The extension to reducible finite conservative generators is derived here. -/
theorem feynmanKac {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) (i : ι) (a : ι → ℝ)
    (t : ℝ≥0) :
    (∫ ω, Real.exp (∫ s in (0 : ℝ)..t, a (ctmcPath Q i ω s.toNNReal)) ∂ctmcInputMeasure hQ) =
      (ctmcTransition (Q + Matrix.diagonal a) t *ᵥ 1) i := by
  classical
  let : Nonempty ι := ⟨i⟩
  by_cases hz : t = 0
  · subst t; simp
  have ht : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hz)
  let δ (n : ℕ) : ℝ≥0 := t / n
  let S (n : ℕ) (ω : ℕ → (ι → ι) × ℝ) := (δ n : ℝ) * ∑ k : Fin n,
    a (ctmcPath Q i ω ((k.val + 1 : ℕ) • δ n))
  let B := ∑ j, ‖a j‖
  have hB (j : ι) : ‖a j‖ ≤ B := Finset.single_le_sum (fun j _ => norm_nonneg (a j)) (by simp)
  have hlim := tendsto_integral_of_dominated_convergence (μ := ctmcInputMeasure hQ)
    (F := fun n ω => Real.exp (S n ω)) (f := fun ω => Real.exp (∫ s in (0 : ℝ)..t,
      a (ctmcPath Q i ω s.toNNReal))) (fun _ => Real.exp (t * B)) (fun n => by
      have hm (k : Fin n) := (measurable_of_finite a).comp
        (measurable_ctmcPath (Q := Q) i ((k.val + 1 : ℕ) • δ n))
      exact (measurable_const.mul
        (Finset.measurable_sum _ fun k _ => hm k)).exp.aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      by_cases hn : n = 0
      · subst n
        simpa [S, δ, B] using mul_nonneg t.2 (Finset.sum_nonneg fun j _ => norm_nonneg (a j))
      have hd : (δ n : ℝ) * (n : ℝ) = t := by simp [δ, hn]
      calc S n ω ≤ (δ n : ℝ) * ∑ _ : Fin n, B := by
              apply mul_le_mul_of_nonneg_left _ (δ n).2
              exact Finset.sum_le_sum fun k _ => (le_abs_self _).trans (hB _)
        _ = t * B := by simp [← mul_assoc, hd]) (.of_forall fun ω => by
      apply Real.continuous_exp.continuousAt.tendsto.comp
      have hm : Measurable fun s : ℝ => a (ctmcPath Q i ω s.toNNReal) :=
        (measurable_of_finite a).comp ((measurable_ctmcPath_uncurry i).comp
          (continuous_real_toNNReal.measurable.prodMk measurable_const))
      have h := mesh_limit hm (fun _ => hB _) (fun s _ =>
        continuousWithinAt_const.congr_of_eventuallyEq
        ((path_right Q i ω s).mono fun _ he => congrArg a he) rfl) (t := t) ht
      convert h using 1
      funext n
      dsimp [S, δ]
      push_cast
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      congr 2
      apply NNReal.coe_injective
      push_cast
      rw [Real.coe_toNNReal _ (by positivity)]
      simp [nsmul_eq_mul])
  have he (n : ℕ) := mesh_expectation hQ i a (δ n) n
  have htrot : Tendsto (fun n : ℕ =>
      (ctmcTransition Q (δ n) * ctmcTransition (Matrix.diagonal a) (δ n)) ^ n)
      atTop (𝓝 (ctmcTransition (Q + Matrix.diagonal a) t)) := by
    open scoped Matrix.Norms.Operator in
    have H := MathlibExt.Analysis.Normed.Algebra.TrotterProductFormula.tendsto_trotter_product
      ((t : ℝ) • Q) ((t : ℝ) • Matrix.diagonal a)
    have hscale (A : Matrix ι ι ℝ) (n : ℕ) : (n : ℚ)⁻¹ • ((t : ℝ) • A) = (δ n : ℝ) • A := by
      rw [← Rat.cast_smul_eq_qsmul ℝ, smul_smul]
      congr 1
      simp [δ, div_eq_mul_inv, mul_comm]
    simp only [hscale] at H
    unfold ctmcTransition
    rw [smul_add]
    exact H
  have H := ((show Continuous (fun A : Matrix ι ι ℝ => (A *ᵥ 1) i) from
    (continuous_apply i).comp
      (continuous_id.matrix_mulVec continuous_const)).continuousAt.tendsto.comp htrot)
  exact tendsto_nhds_unique hlim (H.congr fun n => (he n).symm)

/-- If the finite environment has rate matrix `Q` and every complex eigenvalue of
`Q + diag a` has negative real part, then there are `C,γ > 0`, uniform in the initial state,
such that `Eᵢ exp(∫₀ᵗ a(Iₛ) ds) ≤ C exp(-γt)` at all nonnegative times. For contraction of
moment order `p` the potential is `aᵢ = -pρᵢ`.

Sources: Cloez et al., arXiv:1706.09163v1, §1.1, proof of Lemma 1.1; the sufficient
negative-spectral-abscissa criterion here does not require irreducibility. -/
theorem occupation_decay_of_hurwitz {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) (a : ι → ℝ)
    (h : (Q + Matrix.diagonal a).IsHurwitz) : ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ i (t : ℝ≥0),
      (∫ ω, Real.exp (∫ s in (0 : ℝ)..t, a (ctmcPath Q i ω s.toNNReal)) ∂ctmcInputMeasure hQ) ≤
        C * Real.exp (-(γ * t)) := by
  obtain ⟨C, γ, hC, hγ, H⟩ := h.exists_norm_exp_smul_mulVec_le
  refine ⟨C, γ, hC, hγ, fun i t => ?_⟩
  let : Nonempty ι := ⟨i⟩
  rw [feynmanKac hQ]
  calc _ ≤ ‖(ctmcTransition (Q + Matrix.diagonal a) t *ᵥ 1) i‖ := le_abs_self _
    _ ≤ ‖ctmcTransition (Q + Matrix.diagonal a) t *ᵥ 1‖ := norm_le_pi_norm _ i
    _ ≤ _ := by simpa [ctmcTransition] using H t t.2 (1 : ι → ℝ)

/-- For common-environment trajectories in a real inner product space driven by a finite chain
with generator `Q`, assume the one-sided bounds `⟪u-v,Vᵢ(u)-Vᵢ(v)⟫ ≤ -ρᵢ ‖u-v‖²`. Fix
`p > 0` such that every complex eigenvalue of `Q + diag(-pρ)` has negative real part. Then
there are `C,γ > 0` independent of initial positions `x,y` and environment `i` such that
the expected `p`th power of the separation at every `t ≥ 0` is at most
`C exp(-γt) ‖x-y‖ᵖ`. At the observation time `t`, the scalar `‖X(t)-Y(t)‖ᵖ` is assumed
a.e. strongly measurable under the chain's input law. Almost surely the paths start at `x,y`,
are continuous on nonnegative time, and have the prescribed right derivatives with the same driver.

Sources: derived here from Cloez et al., arXiv:1706.09163v1, §1.1 (proof of Lemma 1.1)
and §1.3 (1.5), using the pathwise norm bound and Feynman–Kac. -/
theorem synchronous_moment_decay {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) {ρ : ι → ℝ}
    {V : ι → E → E} (hV : ∀ i u v, ⟪u - v, V i u - V i v⟫_ℝ ≤ -ρ i * ‖u - v‖ ^ 2)
    {p : ℝ} (hp : 0 < p) (h : (Q + Matrix.diagonal (fun j => -p * ρ j)).IsHurwitz) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ (i : ι) (x y : E)
      (X Y : (ℕ → (ι → ι) × ℝ) → ℝ → E) (t : ℝ≥0),
      AEStronglyMeasurable (fun ω => ‖X ω t - Y ω t‖ ^ p) (ctmcInputMeasure hQ) →
      (∀ᵐ ω ∂ctmcInputMeasure hQ,
        IsTrajectory V (fun s => ctmcPath Q i ω s.toNNReal) x (X ω) ∧
        IsTrajectory V (fun s => ctmcPath Q i ω s.toNNReal) y (Y ω)) →
      (∫ ω, ‖X ω t - Y ω t‖ ^ p ∂ctmcInputMeasure hQ) ≤
        C * Real.exp (-(γ * t)) * ‖x - y‖ ^ p := by
  let a (j : ι) := -p * ρ j
  obtain ⟨C, γ, hC, hγ, H⟩ := occupation_decay_of_hurwitz hQ a h
  refine ⟨C, γ, hC, hγ, fun i x y X Y t hm hXY => ?_⟩
  let W (ω : ℕ → (ι → ι) × ℝ) := Real.exp (∫ s in (0 : ℝ)..t, a (ctmcPath Q i ω s.toNNReal))
  have hmeas : Measurable W := by
    have m : Measurable fun z : ℝ × (ℕ → (ι → ι) × ℝ) => a (ctmcPath Q i z.2 z.1.toNNReal) :=
      (measurable_of_finite a).comp ((measurable_ctmcPath_uncurry i).comp
        ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))
    simp only [W, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.2)]
    exact (m.stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (Ioc 0 (t : ℝ)))).measurable.exp
  have hW : Integrable W (ctmcInputMeasure hQ) := by
    apply Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp ((∑ j, ‖a j‖) * t))
    apply Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    refine (le_abs_self _).trans ?_
    simpa [Real.norm_eq_abs, abs_of_nonneg t.2] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ))
        (f := fun s => a (ctmcPath Q i ω s.toNNReal)) (C := ∑ j, ‖a j‖)
        (fun s _ => Finset.single_le_sum (fun j _ => norm_nonneg (a j)) (Finset.mem_univ _))
  have bd : ∀ᵐ ω ∂ctmcInputMeasure hQ, ‖X ω t - Y ω t‖ ^ p ≤ W ω * ‖x - y‖ ^ p := by
    filter_upwards [hXY] with ω hω
    have d := synchronous_distance_le (I := fun s => ctmcPath Q i ω s.toNNReal)
      (t := (t : ℝ)) ((measurable_ctmcPath_uncurry (Q := Q) i).comp
      (continuous_real_toNNReal.measurable.prodMk measurable_const))
      (fun s _ => path_right Q i ω s) hV hω.1 hω.2 t.2
    have b := Real.rpow_le_rpow (norm_nonneg _) d hp.le
    rw [Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Real.exp_mul] at b
    change _ ≤ Real.exp (∫ s in (0 : ℝ)..(t : ℝ), -p * ρ (ctmcPath Q i ω s.toNNReal)) * _
    rw [intervalIntegral.integral_const_mul]
    rw [neg_mul, mul_comm p]
    simpa only [neg_mul] using b
  have hi := hW.mul_const (‖x - y‖ ^ p)
  have hxy := hi.mono' hm (bd.mono fun ω hb => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hb)
  calc _ ≤ ∫ ω, W ω * ‖x - y‖ ^ p ∂ctmcInputMeasure hQ := integral_mono_ae hxy hi bd
    _ ≤ _ := by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right (H i t)
                  (Real.rpow_nonneg (norm_nonneg _) _)

section SmallMoments

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

-- Solve the Poisson equation by removing the constant right nullspace.
omit [DecidableEq ι] in
private theorem exists_corrector {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q)
    (hirr : MetaMathlibExt.Matrix.IsSupportIrreducible Q) {ν : ι → ℝ}
    (hs : ∑ j, ν j = 1) (hν : ν ᵥ* Q = 0) (ρ : ι → ℝ) :
    ∃ u, Q *ᵥ u = ρ - (ν ⬝ᵥ ρ) • 1 := by
  classical
  let B := Q - Matrix.vecMulVec 1 ν
  have h1 : ν ⬝ᵥ 1 = 1 := (dotProduct_one ν).trans hs
  have hB (v : ι → ℝ) : B *ᵥ v = Q *ᵥ v - (ν ⬝ᵥ v) • 1 := by
    dsimp only [B]
    rw [Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  have hav (v : ι → ℝ) : ν ⬝ᵥ (B *ᵥ v) = -(ν ⬝ᵥ v) := by
    rw [hB, dotProduct_sub, Matrix.dotProduct_mulVec, hν, zero_dotProduct,
      dotProduct_smul, h1, smul_eq_mul, mul_one, zero_sub]
  have hdet : B.det ≠ 0 := by
    intro h
    obtain ⟨v, hv, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have hcenter : ν ⬝ᵥ v = 0 := by simpa [hzero] using (hav v).symm
    have hker : Q *ᵥ v = 0 := by simpa [hB, hcenter] using hzero
    obtain ⟨c, hc⟩ := hirr.eq_smul_of_mulVec_eq_smul (fun _ _ hij => hQ.nonneg_of_ne hij)
      (v := 1) (r := 0) (fun _ => zero_lt_one) (by simpa using hQ.mulVec_one)
      (by simpa using hker)
    have hc0 : c = 0 := by simpa [hc, dotProduct_smul, h1] using hcenter
    exact hv (by simp [hc, hc0])
  obtain ⟨u, hu⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    (B.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet))) ρ
  have hmean : ν ⬝ᵥ ρ = -(ν ⬝ᵥ u) := by simpa only [hu] using hav u
  refine ⟨u, ?_⟩
  rw [hB] at hu
  rw [hmean, neg_smul, ← hu]
  abel

/-- Suppose the finite conservative generator `Q` has strongly connected off-diagonal
support, `ν Q = 0`, the entries of `ν` sum to one, and `ν·ρ > 0`. For every sufficiently
small positive `p`, the tilted generator `Q + diag(-pρ)` has all its complex eigenvalues
in the open left half-plane. In particular this applies to the invariant probability vector;
the proof only uses stationarity and normalization of `ν`.

Sources: Cloez et al., arXiv:1706.09163v1, §1.1, proof of Lemma 1.1, with `a = -ρ`.
The proof here uses a solution of the finite Poisson equation instead of differentiating
a family of eigenvectors. -/
theorem eventually_hurwitz_of_average_pos {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q)
    (hirr : MetaMathlibExt.Matrix.IsSupportIrreducible Q) {ν ρ : ι → ℝ}
    (hs : ∑ j, ν j = 1) (hν : ν ᵥ* Q = 0) (hm : 0 < ν ⬝ᵥ ρ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, (Q + diagonal (fun j => -p * ρ j)).IsHurwitz := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl he => simp at hs
  | inr he =>
    obtain ⟨u, hu⟩ := exists_corrector hQ hirr hs hν ρ
    have H : ∀ᶠ p : ℝ in 𝓝 0, ∀ j,
        0 < 1 + p * u j ∧ 0 < ν ⬝ᵥ ρ + p * ρ j * u j := by
      refine eventually_all.mpr fun j => ?_
      exact (continuousAt_const.eventually_lt (g := fun p : ℝ => 1 + p * u j)
        (by fun_prop) (by simp)).and (continuousAt_const.eventually_lt
        (g := fun p : ℝ => ν ⬝ᵥ ρ + p * ρ j * u j) (by fun_prop) (by simpa using hm))
    filter_upwards [H.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with p hp hp0
    let A := Q + diagonal (fun j => -p * ρ j)
    let v : ι → ℝ := 1 + p • u
    have hoff (i j : ι) (hij : i ≠ j) : A i j = Q i j := by simp [A, hij]
    have hA : MetaMathlibExt.Matrix.IsSupportIrreducible A :=
      .of_reachable (r := fun i j => i ≠ j ∧ Q i j ≠ 0) hirr
        (fun {_ _} h => ⟨h.1, by simpa only [hoff _ _ h.1] using h.2⟩)
    have hpos (i j : ι) (hij : i ≠ j) : 0 ≤ A i j := (hoff i j hij) ▸ hQ.nonneg_of_ne hij
    obtain ⟨r, b, _, hb, _, _, hbA⟩ := hA.exists_perron hpos
    have hv (j : ι) : 0 < v j := (hp j).1
    have hAv (j : ι) : (A *ᵥ v) j < 0 := by
      have hj := congrFun hu j
      have hlt := mul_pos (show 0 < p from hp0) (hp j).2
      simp only [A, v, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
        hQ.mulVec_one, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
        Matrix.mulVec_diagonal, Pi.sub_apply] at hj ⊢
      rw [hj]
      nlinarith
    have hdot : 0 < b ⬝ᵥ v := Finset.sum_pos (fun j _ => mul_pos (hb j) (hv j)) Finset.univ_nonempty
    have hneg : b ⬝ᵥ (A *ᵥ v) < 0 := Finset.sum_neg
      (fun j _ => mul_neg_of_pos_of_neg (hb j) (hAv j)) Finset.univ_nonempty
    rw [Matrix.dotProduct_mulVec, hbA, smul_dotProduct, smul_eq_mul] at hneg
    have hr : r < 0 := neg_of_mul_neg_left hneg hdot.le
    exact fun z hz => (hA.re_le_of_mem_spectrum hpos hb hbA hz).trans_lt hr

end SmallMoments

end MarkovSwitchedODE
