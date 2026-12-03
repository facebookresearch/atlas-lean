/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Gronwall
public import MathlibExt.Analysis.ODE.ImplicitRungeKutta
import MathlibExt.Analysis.ODE.OneStepStability
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Lipschitz bounds and convergence for explicit Runge–Kutta methods

We use the forward-substitution stages of a general Butcher tableau. Its nodes need not
be the row sums. With first node zero the first derivative stage is evaluated at the
starting time. Only the actual stage times need belong to the time interval.

## References

* Endre Süli, *Numerical Solution of Ordinary Differential Equations*, University of Oxford,
  2 March 2022, §§2.3–2.4, pp. 9–13: (22)–(28), Theorems 4–5, Definitions 2–3 and (29).
  <https://people.maths.ox.ac.uk/suli/nsodes.pdf>. Equation (29) has row-sum nodes; the
  bounds below follow by induction and also apply to independently chosen nodes.
-/

@[expose] public section

namespace MathlibExt.Analysis.ODE.ImplicitRungeKutta.ButcherTableau

open Set Filter Topology

variable {s : ℕ} (T : ButcherTableau s)

/-- Maximum absolute row sum of the stage matrix. For an explicit tableau only columns
strictly before the row contribute. -/
noncomputable def maxRowMass : NNReal := Finset.univ.sup fun i ↦ ∑ j, ‖T.a i j‖₊

/-- Sum of the absolute update weights. -/
noncomputable def weightMass : NNReal := ∑ i, ‖T.b i‖₊

/-- Uniform increment Lipschitz constant for steps between zero and `h₀`. -/
noncomputable def incrementBound (L h₀ : NNReal) : NNReal :=
  L * T.weightMass * (1 + h₀ * L * T.maxRowMass) ^ (s - 1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivative evaluated at a forward-substitution stage (not the stage state itself). -/
noncomputable def stageField (f : ℝ → E → E) (t : ℝ) (y : E) (h : ℝ) (i : Fin s) : E :=
  f (t + T.c i * h) (T.explicitStages f t y h i)

/-- With first node zero, the first derivative stage is the field at the starting point.
No row-sum condition on any of the later nodes is needed. -/
theorem stageField_first (f : ℝ → E → E) (t : ℝ) (y : E) (h : ℝ) (i : Fin s)
    (hi : i.val = 0) (hc : T.c i = 0) : T.stageField f t y h i = f t y := by
  have hlt (j : Fin s) : ¬ j < i := by change ¬ j.val < i.val; omega
  simp [stageField, explicitStages, hi, explicitStageRow, hc, hlt]

/-- Weighted derivative sum, including at step size zero. -/
noncomputable def increment (f : ℝ → E → E) (t : ℝ) (y : E) (h : ℝ) : E :=
  ∑ i, T.b i • T.stageField f t y h i

/-- The forward-substitution step uses the weighted derivative sum as its increment. -/
theorem step_explicitStages_eq (f : ℝ → E → E) (t : ℝ) (y : E) (h : ℝ) :
    T.step f t y h (T.explicitStages f t y h) = y + h • T.increment f t y h := rfl

private theorem weighted_sub_le {w : Fin s → ℝ} {u v : Fin s → E} {M : ℝ}
    (hM : ∀ i, w i ≠ 0 → ‖u i - v i‖ ≤ M) :
    ‖(∑ i, w i • u i) - ∑ i, w i • v i‖ ≤ (∑ i, |w i|) * M := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  by_cases hi : w i = 0
  · simp [hi]
  · exact mul_le_mul_of_nonneg_left (hM i hi) (abs_nonneg _)

private theorem rowMass_le (i : Fin s) : (∑ j, |T.a i j|) ≤ (T.maxRowMass : ℝ) := by
  have H : (∑ j, ‖T.a i j‖₊) ≤ T.maxRowMass := Finset.le_sup (f := fun k ↦ ∑ j, ‖T.a k j‖₊)
    (Finset.mem_univ i)
  simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using (NNReal.coe_le_coe.mpr H)

variable {T} {f : ℝ → E → E} {t h : ℝ} {L : NNReal}

private theorem stageField_diff_le (hA : T.IsExplicit) (hh : 0 ≤ h) (y z : E) (i : Fin s)
    (hf : LipschitzWith L (f (t + T.c i * h))) {M : ℝ} (hM : 0 ≤ M)
    (hprev : ∀ j < i, ‖T.stageField f t y h j - T.stageField f t z h j‖ ≤ M) :
    ‖T.stageField f t y h i - T.stageField f t z h i‖ ≤
      L * (‖y - z‖ + h * (T.maxRowMass * M)) := by
  have hs := weighted_sub_le (w := T.a i) (fun j hj ↦ hprev j
    (lt_of_not_ge fun hij ↦ hj (hA i j hij)))
  have hr (u : E) := T.isStageSolution_explicitStages f t u h hA i
  have hf' := hf.dist_le_mul (T.explicitStages f t y h i) (T.explicitStages f t z h i)
  rw [dist_eq_norm, dist_eq_norm] at hf'
  refine hf'.trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
  rw [hr y, hr z, add_sub_add_comm, ← smul_sub]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
  exact mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_right (T.rowMass_le i) hM)) hh

/-- At stage `i` (indexed from zero), the derivative-stage map has state Lipschitz bound
`L (1 + h L β)^i`, where `β` is the maximum absolute row sum. Only field estimates at
this step's stage times are required. -/
theorem norm_stageField_sub_le (hA : T.IsExplicit) (hh : 0 ≤ h)
    (hf : ∀ i, LipschitzWith L (f (t + T.c i * h))) (y z : E) (i : Fin s) :
    ‖T.stageField f t y h i - T.stageField f t z h i‖ ≤
      L * (1 + h * L * T.maxRowMass) ^ i.val * ‖y - z‖ := by
  let q : ℝ := 1 + h * L * T.maxRowMass
  have hq : 1 ≤ q := le_add_of_nonneg_right (by positivity)
  suffices H : ∀ n : ℕ, ∀ j : Fin s, j.val ≤ n →
      ‖T.stageField f t y h j - T.stageField f t z h j‖ ≤ L * q ^ n * ‖y - z‖ by
    exact H i.val i le_rfl
  intro n
  induction n with
  | zero =>
    intro j hj
    have H := stageField_diff_le hA hh y z j (hf j) (M := 0) le_rfl
      (fun k hk ↦ False.elim (by change k.val < j.val at hk; omega))
    simpa using H
  | succ n ih =>
    intro j hj
    have hn : 1 ≤ q ^ n := one_le_pow₀ hq
    refine (stageField_diff_le hA hh y z j (hf j) (M := L * q ^ n * ‖y - z‖)
      (by positivity) (fun k hk ↦ ih k (by change k.val < j.val at hk; omega))).trans ?_
    have he : ‖y - z‖ ≤ q ^ n * ‖y - z‖ := le_mul_of_one_le_left (norm_nonneg _) hn
    calc
      _ ≤ L * (q ^ n * ‖y - z‖ + h * (T.maxRowMass * (L * q ^ n * ‖y - z‖))) := by gcongr
      _ = _ := by rw [pow_succ]; dsimp [q]; ring

/-- The state Lipschitz constant of the increment is uniform over `0 ≤ h ≤ h₀`.
The field need be `L`-Lipschitz only at the nodes of the step under consideration. -/
theorem lipschitzWith_increment (hA : T.IsExplicit) {h₀ : NNReal} (hh : h ∈ Icc 0 (h₀ : ℝ))
    (hf : ∀ i, LipschitzWith L (f (t + T.c i * h))) :
    LipschitzWith (T.incrementBound L h₀) (fun y ↦ T.increment f t y h) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  simp only [dist_eq_norm, incrementBound, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_add,
    NNReal.coe_one, weightMass, NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
  let q : ℝ := 1 + h₀ * (L : ℝ) * T.maxRowMass
  have hq : 1 ≤ q := le_add_of_nonneg_right (by positivity)
  have hh' := hh.1
  have hb : 1 + h * L * T.maxRowMass ≤ q := by dsimp [q]; gcongr; exact hh.2
  calc
    _ ≤ (∑ i, |T.b i|) * (L * q ^ (s - 1) * ‖y - z‖) := weighted_sub_le fun i _ ↦ by
      refine (norm_stageField_sub_le hA hh.1 hf y z i).trans ?_
      have hi : i.val ≤ s - 1 := Nat.le_sub_one_of_lt i.isLt
      have hp := (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + h * L * T.maxRowMass) hb i.val).trans
        (pow_le_pow_right₀ hq hi)
      gcongr
    _ = _ := by dsimp [q]; ring

/-- At zero step every stage state equals its starting value. A consistent tableau
therefore evaluates the field itself, regardless of the nodes. -/
theorem increment_zero (hA : T.IsExplicit) (hb : T.IsConsistent) (f : ℝ → E → E) (t : ℝ) (y : E) :
    T.increment f t y 0 = f t y := by
  have hs (i : Fin s) : T.explicitStages f t y 0 i = y := by
    simpa using T.isStageSolution_explicitStages f t y 0 hA i
  simp only [increment, stageField, hs, mul_zero, add_zero, ← Finset.sum_smul,
    show ∑ i, T.b i = 1 from hb, one_smul]

/-- Truncation error per unit step, evaluated on the reference solution (for positive `h`). -/
noncomputable def truncation (T : ButcherTableau s) (f : ℝ → E → E) (y : ℝ → E) (t h : ℝ) : E :=
  h⁻¹ • (y (t + h) - y t) - T.increment f t (y t) h

/-- Numerical solution on the fixed-step grid, starting at `u`. Only the prefix ending
in the interval under consideration is used in the error estimates. -/
noncomputable def trajectory (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ) (u : E) : ℕ → E
  | 0 => u
  | n + 1 => let v := T.trajectory f t₀ h u n
             v + h • T.increment f (t₀ + n * h) v h

private theorem gronwallUnit_nonneg (a : NNReal) {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ gronwallBound 0 a 1 D := by
  simpa only [gronwallBound_x0] using
    (gronwallBound_mono (δ := 0) le_rfl (ε := 1) zero_le_one a.coe_nonneg hD)

private theorem gronwallUnit_succ (a : NNReal) (d h : ℝ) :
    (1 + h * a) * gronwallBound 0 a 1 d + h ≤ gronwallBound 0 a 1 (d + h) := by
  by_cases ha : a = 0
  · simp [gronwallBound_K0, ha]
  have ha' : 0 < (a : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero ha)
  simp only [gronwallBound_of_K_ne_0 ha'.ne', zero_mul, zero_add, one_div,
    ← div_eq_inv_mul]
  apply (le_div_iff₀ ha').2
  rw [mul_add, Real.exp_add]
  have hx : 1 + h * a ≤ Real.exp (a * h) := by
    simpa only [add_comm, mul_comm] using Real.add_one_le_exp ((a : ℝ) * h)
  have hscale := mul_le_mul_of_nonneg_left hx (Real.exp_pos ((a : ℝ) * d)).le
  have hcancel := div_mul_cancel₀ (Real.exp ((a : ℝ) * d) - 1) ha'.ne'
  nlinarith only [hscale, hcancel, congrArg (fun x : ℝ ↦ h * a * x) hcancel]

private theorem local_error_step {y : ℝ → E} {v : E} {B : NNReal} (hh : 0 < h)
    (hΦ : LipschitzWith B (fun u ↦ T.increment f t u h)) :
    ‖y (t + h) - (v + h • T.increment f t v h)‖ ≤
      (1 + h * B) * ‖y t - v‖ + h * ‖T.truncation f y t h‖ := by
  have hid : y (t + h) - (v + h • T.increment f t v h) =
      (y t - v + h • (T.increment f t (y t) h - T.increment f t v h)) +
      h • T.truncation f y t h := by
    rw [truncation, smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
    abel
  have hL := hΦ.dist_le_mul (y t) v
  rw [dist_eq_norm, dist_eq_norm] at hL
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_of_nonneg hh.le]
  refine add_le_add ?_ le_rfl
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hh.le, add_mul, one_mul, mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hL hh.le)

private theorem exactStart_error_le (hA : T.IsExplicit) {h₀ : NNReal} {t₀ : ℝ} {y : ℝ → E}
    {M : ℝ} (hM : 0 ≤ M) (hh : h ∈ Ioc 0 (h₀ : ℝ)) (n : ℕ)
    (hf : ∀ k < n, ∀ i, LipschitzWith L (f ((t₀ + k * h) + T.c i * h)))
    (htr : ∀ k < n, ‖T.truncation f y (t₀ + k * h) h‖ ≤ M) :
    ‖y (t₀ + n * h) - T.trajectory f t₀ h (y t₀) n‖ ≤
      gronwallBound 0 (T.incrementBound L h₀) 1 (n * h) * M := by
  let B := T.incrementBound L h₀
  induction n with
  | zero => simp [trajectory, gronwallBound_x0]
  | succ n ih =>
    have hpre := ih (fun k hk ↦ hf k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ htr k (Nat.lt_succ_of_lt hk))
    have hΦ := lipschitzWith_increment hA ⟨hh.1.le, hh.2⟩ (hf n n.lt_succ_self)
    have hstep := local_error_step (y := y) (v := T.trajectory f t₀ h (y t₀) n) hh.1 hΦ
    have he := htr n n.lt_succ_self
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, trajectory]
    refine hstep.trans ?_
    calc
      _ ≤ (1 + h * B) * (gronwallBound 0 B 1 (n * h) * M) + h * M :=
        add_le_add (mul_le_mul_of_nonneg_left hpre (by have := hh.1; positivity))
          (mul_le_mul_of_nonneg_left he hh.1.le)
      _ = ((1 + h * B) * gronwallBound 0 B 1 (n * h) + h) * M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (gronwallUnit_succ B _ _) hM

/-- From an exact start, a per-unit-step truncation bound `K h^p` gives the same order
on the full horizon `D`. For `B = incrementBound L h₀ > 0` the coefficient is
`K (exp (B D) - 1) / B`; for `B = 0` it is `K D`. The field Lipschitz hypotheses are
used only on the stated interval, and the stage times of every actual step lie in it. -/
theorem global_error_le_of_order (hA : T.IsExplicit) {h₀ : NNReal} {t₀ D K : ℝ} {y : ℝ → E}
    (p : ℕ) (hK : 0 ≤ K) (hh : h ∈ Ioc 0 (h₀ : ℝ)) (n : ℕ) (hn : n * h ≤ D)
    (hf : ∀ t ∈ Icc t₀ (t₀ + D), LipschitzWith L (f t))
    (hc : ∀ k < n, ∀ i, t₀ + k * h + T.c i * h ∈ Icc t₀ (t₀ + D))
    (htr : ∀ k < n, ‖T.truncation f y (t₀ + k * h) h‖ ≤ K * h ^ p) :
    ‖y (t₀ + n * h) - T.trajectory f t₀ h (y t₀) n‖ ≤
      gronwallBound 0 (T.incrementBound L h₀) 1 D * (K * h ^ p) := by
  have hnneg : 0 ≤ K * h ^ p := mul_nonneg hK (pow_nonneg hh.1.le _)
  exact (exactStart_error_le hA hnneg hh n (fun k hk i ↦ hf _ (hc k hk i)) htr).trans
    (mul_le_mul_of_nonneg_right
      (gronwallBound_mono le_rfl zero_le_one (NNReal.coe_nonneg _) hn) hnneg)

private theorem trajectory_start_le (hA : T.IsExplicit) {h₀ : NNReal} {t₀ : ℝ} (u v : E)
    (hh : h ∈ Ioc 0 (h₀ : ℝ)) (n : ℕ)
    (hf : ∀ k < n, ∀ i, LipschitzWith L (f ((t₀ + k * h) + T.c i * h))) :
    ‖T.trajectory f t₀ h u n - T.trajectory f t₀ h v n‖ ≤
      Real.exp (T.incrementBound L h₀ * ((n : ℝ) * h)) * ‖u - v‖ := by
  let grid (k : ℕ) : ℝ := t₀ + k * h
  have hd (k : ℕ) : grid (k + 1) - grid k = h := by simp [grid, add_mul]
  have hrun (w : E) (k : ℕ) : T.trajectory f t₀ h w (k + 1) = T.trajectory f t₀ h w k +
      (grid (k + 1) - grid k) •
        T.increment f (grid k) (T.trajectory f t₀ h w k) (grid (k + 1) - grid k) := by
    rw [hd]; rfl
  have H := OneStepMethod.norm_sub_le_of_lipschitzWith (J := n) (t := grid) (Φ := T.increment f)
    (x := T.trajectory f t₀ h u) (z := T.trajectory f t₀ h v) (δ := fun _ ↦ (0 : E))
    (fun k _ ↦ sub_nonneg.mp ((hd k).symm ▸ hh.1.le))
    (fun k hk ↦ by rw [hd]; exact lipschitzWith_increment hA ⟨hh.1.le, hh.2⟩ (hf k hk))
    (fun k _ ↦ hrun u k) (fun k _ ↦ by simpa only [add_zero] using hrun v k) n le_rfl
  simpa [grid, trajectory] using H

private theorem continuousOn_increment_along {α : Type*} [TopologicalSpace α] {S : Set α}
    {I : Set ℝ} {τ η : α → ℝ} {v : α → E}
    (hf : ContinuousOn (Function.uncurry f) (I ×ˢ univ)) (ht : ContinuousOn τ S)
    (hh : ContinuousOn η S) (hv : ContinuousOn v S) (hc : ∀ x ∈ S, ∀ i, τ x + T.c i * η x ∈ I) :
    ContinuousOn (fun x ↦ T.increment f (τ x) (v x) (η x)) S := by
  have field (i : Fin s) {g : α → E} (hg : ContinuousOn g S) :
      ContinuousOn (fun x ↦ f (τ x + T.c i * η x) (g x)) S :=
    hf.comp ((ht.add (continuousOn_const.mul hh)).prodMk hg) (fun x hx ↦ ⟨hc x hx i, trivial⟩)
  have row (n : ℕ) (i : Fin s) : ContinuousOn
      (fun x ↦ T.explicitStageRow f (τ x) (v x) (η x) n i) S := by
    induction n generalizing i with
    | zero => exact hv
    | succ n ih =>
      by_cases hi : i.val = n
      · simp only [explicitStageRow, ite_eq_left hi]
        apply hv.add (hh.smul ?_)
        apply continuousOn_finsetSum
        intro j _
        split
        · exact continuousOn_const.smul (field j (ih j))
        · exact continuousOn_const
      · simpa only [explicitStageRow, ite_eq_right hi] using ih i
  apply continuousOn_finsetSum
  intro i _
  exact continuousOn_const.smul (field i (row _ i))

private def domain (T : ButcherTableau s) (I : Set ℝ) (H : ℝ) : Set (ℝ × ℝ) :=
  (I ×ˢ Icc 0 H) ∩ ⋂ i : Fin s, (fun p : ℝ × ℝ ↦ p.1 + T.c i * p.2) ⁻¹' I

private theorem domain_compact {a b H : ℝ} : IsCompact (T.domain (Icc a b) H) := by
  apply (isCompact_Icc.prod isCompact_Icc).inter_right
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (continuous_fst.add
    (continuous_const.mul continuous_snd))

private theorem uniform_increment {a b : ℝ} {H : NNReal} {y : ℝ → E} (hA : T.IsExplicit)
    (hb : T.IsConsistent) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hy : ContinuousOn y (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc a b, ∀ h ∈ Icc 0 (H : ℝ), h < δ →
      (∀ i, t + T.c i * h ∈ Icc a b) → ‖T.increment f t (y t) h - f t (y t)‖ < ε := by
  let S := T.domain (Icc a b) H
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ T.increment f p.1 (y p.1) p.2) S :=
    continuousOn_increment_along hf continuous_fst.continuousOn continuous_snd.continuousOn
      (hy.comp continuous_fst.continuousOn fun _ hp ↦ hp.1.1)
      (fun x hx i ↦ Set.mem_iInter.mp hx.2 i)
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp
    (domain_compact.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨δ, hδ, fun t ht h hh hlt hnodes ↦ ?_⟩
  have hmem : (t, h) ∈ S := ⟨⟨ht, hh⟩, Set.mem_iInter.mpr hnodes⟩
  have hzero : (t, 0) ∈ S := ⟨⟨ht, le_rfl, H.coe_nonneg⟩,
    Set.mem_iInter.mpr (fun i ↦ by simpa using ht)⟩
  have hdh : dist (t, h) (t, (0 : ℝ)) < δ := by
    simpa only [dist_prod_same_left, Real.dist_eq, sub_zero, abs_of_nonneg hh.1] using hlt
  simpa only [dist_eq_norm, increment_zero hA hb] using hdist (t, h) hmem (t, 0) hzero hdh

private theorem uniform_slope {a b : ℝ} {y g : ℝ → E} (hg : ContinuousOn g (Icc a b))
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (g t) (Icc a b) t) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc a b, ∀ h > 0, t + h ≤ b → h < δ →
      ‖h⁻¹ • (y (t + h) - y t) - g t‖ ≤ ε := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) ε hε
  refine ⟨δ, hδ, fun t ht h hh hb hlt ↦ ?_⟩
  have hsub : Icc t (t + h) ⊆ Icc a b := Icc_subset_Icc ht.1 hb
  have hd (x) (hx : x ∈ Icc t (t + h)) : HasDerivWithinAt
      (fun r ↦ y r - r • g t) (g x - g t) (Icc t (t + h)) x := by
    simpa only [id_eq, one_smul] using ((hy x (hsub hx)).mono hsub).fun_sub
      ((hasDerivAt_id x).hasDerivWithinAt.smul_const (g t))
  have hn (x) (hx : x ∈ Ico t (t + h)) : ‖g x - g t‖ ≤ ε := by
    have hdxt : dist x t < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith [hx.2]
    simpa only [dist_eq_norm] using (hu x (hsub ⟨hx.1, hx.2.le⟩) t ht hdxt).le
  have H := norm_image_sub_le_of_norm_deriv_le_segment' hd hn (t + h)
    (right_mem_Icc.mpr (le_add_of_nonneg_right hh.le))
  have hx : (y (t + h) - (t + h) • g t) - (y t - t • g t) = y (t + h) - y t - h • g t := by
    rw [add_smul]; abel
  simp only [hx, add_sub_cancel_left] at H
  have hid : h⁻¹ • (y (t + h) - y t) - g t = h⁻¹ • (y (t + h) - y t - h • g t) := by
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
  rw [hid, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  calc
    _ ≤ h⁻¹ * (ε * h) := mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hh.le)
    _ = ε := by field_simp

/-- Uniform consistency along an exact solution. For every positive tolerance all sufficiently
small admissible steps have per-unit-step truncation error below it, uniformly in the mesh point.
Only continuity of the field on the time strip and the differential equation there are assumed. -/
theorem truncation_small (hA : T.IsExplicit) (hb : T.IsConsistent) {a b : ℝ} (H : NNReal)
    {y : ℝ → E} (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (f t (y t)) (Icc a b) t) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc a b, ∀ h ∈ Ioc 0 (H : ℝ), t + h ≤ b → h < δ →
      (∀ i, t + T.c i * h ∈ Icc a b) → ‖T.truncation f y t h‖ < ε := by
  have hyc : ContinuousOn y (Icc a b) := fun t ht ↦ (hy t ht).continuousWithinAt
  have hfc : ContinuousOn (fun t ↦ f t (y t)) (Icc a b) :=
    hf.comp (continuousOn_id.prodMk hyc) (fun t ht ↦ ⟨ht, trivial⟩)
  obtain ⟨δ₁, h₁, hsec⟩ := uniform_slope hfc hy (half_pos hε)
  obtain ⟨δ₂, h₂, hinc⟩ := uniform_increment (H := H) hA hb hf hyc (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun t ht h hh hth hlt hnode ↦ ?_⟩
  have A := hsec t ht h hh.1 hth (lt_min_iff.mp hlt).1
  have B := hinc t ht h ⟨hh.1.le, hh.2⟩ (lt_min_iff.mp hlt).2 hnode
  rw [norm_sub_rev] at B
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f t (y t)) _).trans_lt
    ((add_lt_add_of_le_of_lt A B).trans_eq (add_halves ε))

private theorem mesh_error_le {a D : ℝ} {y : ℝ → E} {H : NNReal} (hA : T.IsExplicit)
    (hL : ∀ t ∈ Icc a (a + D), LipschitzWith L (f t)) {M : ℝ} (hM : 0 ≤ M)
    (u : E) (n : ℕ) (hh : h ∈ Ioc 0 (H : ℝ)) (hn : n * h ≤ D)
    (hc : ∀ k < n, ∀ i, a + k * h + T.c i * h ∈ Icc a (a + D))
    (htr : ∀ k < n, ‖T.truncation f y (a + k * h) h‖ ≤ M) :
    ‖T.trajectory f a h u n - y (a + n * h)‖ ≤
      Real.exp (T.incrementBound L H * D) * ‖u - y a‖ +
        gronwallBound 0 (T.incrementBound L H) 1 D * M := by
  have hf' k hk i := hL _ (hc k hk i)
  have hstart := trajectory_start_le hA u (y a) hh n hf'
  have herr := exactStart_error_le hA hM hh n hf' htr
  rw [norm_sub_rev] at herr
  refine (norm_sub_le_norm_sub_add_norm_sub _ (T.trajectory f a h (y a) n) _).trans
    (add_le_add (hstart.trans ?_) (herr.trans ?_))
  · gcongr
  · exact mul_le_mul_of_nonneg_right
      (gronwallBound_mono le_rfl zero_le_one (NNReal.coe_nonneg _) hn) hM

/-- Convergence to the exact solution at a fixed physical point `x`. Along meshes with
positive steps tending to zero, take any (possibly growing) indices whose grid times tend
to `x` in the interval. Initial values need only tend to the correct initial value. Neither
an order bound nor convergence of the truncation errors is assumed. Nodes of the steps used
must be in the interval, but are not required to be row sums or to lie in their own step. -/
theorem trajectory_tendsto (hA : T.IsExplicit) (hb : T.IsConsistent) {a D x : ℝ} (hD : 0 ≤ D)
    (hx : x ∈ Icc a (a + D)) {H : NNReal} {y : ℝ → E}
    (hf : ContinuousOn (Function.uncurry f) (Icc a (a + D) ×ˢ univ))
    (hL : ∀ t ∈ Icc a (a + D), LipschitzWith L (f t))
    (hy : ∀ t ∈ Icc a (a + D), HasDerivWithinAt y (f t (y t)) (Icc a (a + D)) t)
    {step : ℕ → ℝ} {u : ℕ → E} {n : ℕ → ℕ} (hs : Tendsto step atTop (𝓝 0))
    (hu : Tendsto u atTop (𝓝 (y a))) (ht : Tendsto (fun m ↦ a + n m * step m) atTop (𝓝 x))
    (hadm : ∀ᶠ m in atTop, step m ∈ Ioc 0 (H : ℝ) ∧ n m * step m ≤ D ∧
      ∀ k < n m, ∀ i, a + k * step m + T.c i * step m ∈ Icc a (a + D)) :
    Tendsto (fun m ↦ T.trajectory f a (step m) (u m) (n m)) atTop (𝓝 (y x)) := by
  have htI : ∀ᶠ m in atTop, a + n m * step m ∈ Icc a (a + D) := by
    filter_upwards [hadm] with m hm
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hm.1.1.le),
      add_le_add le_rfl hm.2.1⟩
  have hyt := (hy x hx).continuousWithinAt.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, htI⟩)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let B := T.incrementBound L H
  let C := gronwallBound 0 B 1 D
  have hC : 0 ≤ C := gronwallUnit_nonneg B hD
  let η := (ε / 3) / (C + 1)
  have hη : 0 < η := div_pos (by positivity) (by positivity)
  obtain ⟨δ, hδ, hcons⟩ := truncation_small hA hb H hf hy hη
  have hnear := Metric.tendsto_nhds.mp hyt (ε / 3) (by positivity)
  have hinit := Metric.tendsto_nhds.mp hu ((ε / 3) / Real.exp (B * D)) (by positivity)
  filter_upwards [hadm, hs.eventually_lt_const hδ, hinit, hnear] with m hm hsmall he₀ hend
  obtain ⟨hm, hn, hc⟩ := hm
  have htr (k : ℕ) (hk : k < n m) : ‖T.truncation f y (a + k * step m) (step m)‖ ≤ η := by
    have hkn : (k + 1 : ℝ) * step m ≤ D := (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hk : (k + 1 : ℝ) ≤ n m) hm.1.le).trans hn
    have hk0 : 0 ≤ (k : ℝ) * step m := mul_nonneg (Nat.cast_nonneg _) hm.1.le
    apply (hcons _ ⟨by linarith, by linarith [hm.1]⟩ _ hm (by linarith [hkn]) hsmall (hc k hk)).le
  have herr := mesh_error_le hA hL hη.le (u m) (n m) hm hn hc htr
  change ‖_ - _‖ ≤ Real.exp (B * D) * ‖_ - _‖ + C * η at herr
  have hpart : C * η ≤ ε / 3 := by
    calc
      _ ≤ (C + 1) * η := by gcongr; linarith
      _ = ε / 3 := by dsimp [η]; field_simp
  rw [dist_eq_norm, lt_div_iff₀ (Real.exp_pos _)] at he₀
  change dist (y (a + n m * step m)) (y x) < ε / 3 at hend
  rw [dist_eq_norm] at hend ⊢
  refine (norm_sub_le_norm_sub_add_norm_sub _ (y (a + n m * step m)) _).trans_lt ?_
  linarith only [herr, hpart, he₀, hend]

end MathlibExt.Analysis.ODE.ImplicitRungeKutta.ButcherTableau
