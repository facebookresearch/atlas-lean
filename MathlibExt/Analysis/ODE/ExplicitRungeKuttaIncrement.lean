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

/-- **Maximum absolute row sum.** For an $s$-stage tableau, $β=\sup_{i<s}∑_{j<s}|a_{ij}|$,
with supremum in the nonnegative reals (zero for an empty set of rows).

Source: derived here. -/
noncomputable def maxRowMass : NNReal := Finset.univ.sup fun i ↦ ∑ j, ‖T.a i j‖₊

/-- **Absolute weight sum.** For an $s$-stage tableau with update weights $b_i$,
$γ=∑_{i<s}|b_i|$.

Source: derived here. -/
noncomputable def weightMass : NNReal := ∑ i, ‖T.b i‖₊

/-- **Runge–Kutta increment bound.** For $L,h₀≥0$, this number is
$Lγ(1+h₀ Lβ)^{s-1}$, where $γ=∑_{i<s}|b_i|$ and $β=\sup_{i<s}∑_{j<s}|a_{ij}|$. The
exponent is a natural number, hence is zero when $s=0$.

Source: derived here. -/
noncomputable def incrementBound (L h₀ : NNReal) : NNReal :=
  L * T.weightMass * (1 + h₀ * L * T.maxRowMass) ^ (s - 1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Forward-substitution stage derivative.** At index $i<s$, time $t$, state $y$ and
real step $h$, the stage derivative in a real normed space is $k_i=f(t+c_i h,Y_i)$, where the
forward-substitution
states satisfy $Y_i=y+h∑_{j<i} a_{ij}k_j$.

Source: Endre Süli, *Numerical Solution of Ordinary Differential Equations*, §2.4, equation (29),
p. 13 (row-sum nodes); the formula for independent nodes is derived here. -/
noncomputable def stageField (f : ℝ → E → E) (t : ℝ) (y : E) (h : ℝ) (i : Fin s) : E :=
  f (t + T.c i * h) (T.explicitStages f t y h i)

/-- **First stage at the initial node.** For any $f,t,y,h$, if the stage index $i$ has
value zero and its node is $c_i=0$, then $k_i(t,y;h)=f(t,y)$.

Source: derived here. -/
theorem stageField_first (f : ℝ → E → E) (t : ℝ) (y : E) (h : ℝ) (i : Fin s)
    (hi : i.val = 0) (hc : T.c i = 0) : T.stageField f t y h i = f t y := by
  have hlt (j : Fin s) : ¬ j < i := by change ¬ j.val < i.val; omega
  simp [stageField, explicitStages, hi, explicitStageRow, hc, hlt]

/-- **Runge–Kutta increment.** For any real step $h$, the increment is
$Φ(t,y;h)=∑_{i<s} b_i k_i(t,y;h)$, where $k_i$ is the forward-substitution stage derivative.

Source: Endre Süli, *Numerical Solution of Ordinary Differential Equations*, §2.4, equation (29),
p. 13 (row-sum nodes); the formula for independent nodes is derived here. -/
noncomputable def increment (f : ℝ → E → E) (t : ℝ) (y : E) (h : ℝ) : E :=
  ∑ i, T.b i • T.stageField f t y h i

/-- **Step using forward-substitution stages.** For any $f,t,y$ and real $h$, the
tableau update with its forward-substitution stage states is $y+hΦ(t,y;h)$, where
$Φ(t,y;h)=∑_{i<s} b_i k_i(t,y;h)$.

Source: Endre Süli, *Numerical Solution of Ordinary Differential Equations*, §2.4, equation (29),
p. 13 (row-sum nodes); the formula for independent nodes is derived here. -/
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

/-- **State dependence of a stage derivative.** Assume the tableau is explicit
($a_{ij}=0$ for $i≤j$), $h≥0$, and $f(t+c_j h,·)$ is $L$-Lipschitz for every stage $j$.
For all states $y,z$ and every zero-based stage $i<s$,
$‖k_i(t,y;h)-k_i(t,z;h)‖≤L(1+hLβ)^i‖y-z‖$, where $β$ is the maximum absolute row sum.

Source: derived here. -/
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

/-- **State Lipschitz bound for the increment.** Let the $s$-stage tableau be explicit
($a_{ij}=0$ for $i≤j$), let $0≤h≤h₀$, and suppose $f(t+c_i h,·)$ is $L$-Lipschitz at
every stage time. Then $y↦Φ(t,y;h)$ is $Lγ(1+h₀Lβ)^{s-1}$-Lipschitz, with
$γ=∑_{i<s}|b_i|$, $β=\sup_{i<s}∑_{j<s}|a_{ij}|$ and natural-number subtraction in $s-1$.

Source: derived here. -/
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

/-- **Increment at zero step.** If the tableau is explicit ($a_{ij}=0$ for $i≤j$)
and consistent ($∑_{i<s} b_i=1$), then $Φ(t,y;0)=f(t,y)$ for all $f,t,y$.

Source: Endre Süli, *Numerical Solution of Ordinary Differential Equations*, §2.3, equation (26),
p. 12; the tableau identity is derived here. -/
theorem increment_zero (hA : T.IsExplicit) (hb : T.IsConsistent) (f : ℝ → E → E) (t : ℝ) (y : E) :
    T.increment f t y 0 = f t y := by
  have hs (i : Fin s) : T.explicitStages f t y 0 i = y := by
    simpa using T.isStageSolution_explicitStages f t y 0 hA i
  simp only [increment, stageField, hs, mul_zero, add_zero, ← Finset.sum_smul,
    show ∑ i, T.b i = 1 from hb, one_smul]

/-- **Truncation per unit step.** For any function $y:ℝ→E$ into a real normed space and real $t,h$,
define
$τ(t,h)=h^{-1}(y(t+h)-y(t))-Φ(t,y(t);h)$. With real inversion at zero,
$τ(t,0)=-Φ(t,y(t);0)$.

Source: Endre Süli, *Numerical Solution of Ordinary Differential Equations*, §2.3, equation (23),
p. 10 for positive steps; the value from totalized inversion is derived here. -/
noncomputable def truncation (T : ButcherTableau s) (f : ℝ → E → E) (y : ℝ → E) (t h : ℝ) : E :=
  h⁻¹ • (y (t + h) - y t) - T.increment f t (y t) h

/-- **Fixed-step Runge–Kutta trajectory.** Given a field $f$, initial time $t₀$, step
$h∈ℝ$ and initial state $u$ in a real normed space, the trajectory is the sequence $u_0=u$,
$u_{n+1}=u_n+hΦ(t₀+nh,u_n;h)$ for every $n∈ℕ$.

Source: Endre Süli, *Numerical Solution of Ordinary Differential Equations*, §2.3, equation (22),
p. 9, gives the update on a finite forward grid with initial value $y(x₀)$. The extension to an
arbitrary initial state, any real step, and every natural index is derived here. -/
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

/-- **Global error from an order bound.** Let $T$ be explicit ($a_{ij}=0$ for $i≤j$),
and let the states lie in a real normed space. Let $p,n∈ℕ$, $K≥0$, $0<h≤h₀$ and $nh≤D$.
Put $t_k=t₀+kh$ and $I=[t₀,t₀+D]$. Assume
$f(t,·)$ is $L$-Lipschitz throughout $I$, and for every $k<n$ all stage times $t_k+c_i h$
belong to $I$ and the truncation of $y$ satisfies $‖τ(t_k,h)‖≤Kh^p$. For the trajectory
starting at $u_0=y(t₀)$, $‖y(t_n)-u_n‖≤G(B,D)Kh^p$, where $B$ is `incrementBound L h₀`,
$G(B,D)=(\exp(BD)-1)/B$ if $B>0$, and $G(0,D)=D$.

Source: Endre Süli, *Numerical Solution of Ordinary Differential Equations*, §§2.3–2.4, pp. 9–13
(one-step errors); the stated bound for these stage times is derived here. -/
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

/-- **Uniform decay of the truncation error.** Suppose $T$ is explicit ($a_{ij}=0$
for $i≤j$) and consistent ($∑_{i<s} b_i=1$), $E$ is a real normed space, $f$ is continuous on
$I×E$ for $I=[a,b]$,
and $y$ has derivative $f(t,y(t))$ within $I$ at every $t∈I$. For every $ε>0$ there is
a $δ>0$ such that $‖τ(t,h)‖<ε$ whenever $t∈I$, $0<h<δ$, $t+h≤b$ and $t+c_i h∈I$
for every stage $i$.

Source: Endre Süli, *Numerical Solution of Ordinary Differential Equations*, §2.3, Definition 2,
p. 11 (consistency); this uniform estimate for independent stage nodes is derived here. -/
theorem truncation_small (hA : T.IsExplicit) (hb : T.IsConsistent) {a b : ℝ}
    {y : ℝ → E} (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (f t (y t)) (Icc a b) t) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc a b, ∀ h > 0, t + h ≤ b → h < δ →
      (∀ i, t + T.c i * h ∈ Icc a b) → ‖T.truncation f y t h‖ < ε := by
  have hyc : ContinuousOn y (Icc a b) := fun t ht ↦ (hy t ht).continuousWithinAt
  have hfc : ContinuousOn (fun t ↦ f t (y t)) (Icc a b) :=
    hf.comp (continuousOn_id.prodMk hyc) (fun t ht ↦ ⟨ht, trivial⟩)
  obtain ⟨δ₁, h₁, hsec⟩ := uniform_slope hfc hy (half_pos hε)
  obtain ⟨δ₂, h₂, hinc⟩ := uniform_increment (H := 1) hA hb hf hyc (half_pos hε)
  refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min h₁ h₂) zero_lt_one, fun t ht h hh hth hlt hnode ↦ ?_⟩
  obtain ⟨hδ, hone⟩ := lt_min_iff.mp hlt
  have A := hsec t ht h hh hth (lt_min_iff.mp hδ).1
  have B := hinc t ht h ⟨hh.le, hone.le⟩ (lt_min_iff.mp hδ).2 hnode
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

/-- **Convergence at a fixed physical point.** Let $E$ be a real normed space and $x∈I=[a,a+D]$.
Assume the tableau
is explicit ($a_{ij}=0$ for $i≤j$) and consistent ($∑_{i<s} b_i=1$), $f$ is continuous on
$I×E$, $f(t,·)$ is $L$-Lipschitz for every $t∈I$, and $y$ has derivative $f(t,y(t))$ within
$I$ at each $t∈I$. Let $h_m→0$, $u_m→y(a)$ and $a+n_m h_m→x$ as $m→∞$, with $n_m∈ℕ$.
Suppose eventually $h_m>0$, $n_m h_m≤D$, and $a+kh_m+c_i h_m∈I$ for every $k<n_m$ and
stage $i$. Then the trajectory starting from $u_m$ at $a$ with step $h_m$, evaluated after
$n_m$ steps, tends to $y(x)$.

Source: Endre Süli, *Numerical Solution of Ordinary Differential Equations*, §2.3, Theorem 5,
p. 12; the version with varying starts and independent stage nodes is derived here. -/
theorem trajectory_tendsto (hA : T.IsExplicit) (hb : T.IsConsistent) {a D x : ℝ}
    (hx : x ∈ Icc a (a + D)) {y : ℝ → E}
    (hf : ContinuousOn (Function.uncurry f) (Icc a (a + D) ×ˢ univ))
    (hL : ∀ t ∈ Icc a (a + D), LipschitzWith L (f t))
    (hy : ∀ t ∈ Icc a (a + D), HasDerivWithinAt y (f t (y t)) (Icc a (a + D)) t)
    {step : ℕ → ℝ} {u : ℕ → E} {n : ℕ → ℕ} (hs : Tendsto step atTop (𝓝 0))
    (hu : Tendsto u atTop (𝓝 (y a))) (ht : Tendsto (fun m ↦ a + n m * step m) atTop (𝓝 x))
    (hadm : ∀ᶠ m in atTop, 0 < step m ∧ n m * step m ≤ D ∧
      ∀ k < n m, ∀ i, a + k * step m + T.c i * step m ∈ Icc a (a + D)) :
    Tendsto (fun m ↦ T.trajectory f a (step m) (u m) (n m)) atTop (𝓝 (y x)) := by
  have hD : 0 ≤ D := by linarith [hx.1, hx.2]
  have htI : ∀ᶠ m in atTop, a + n m * step m ∈ Icc a (a + D) := by
    filter_upwards [hadm] with m hm
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hm.1.le),
      add_le_add le_rfl hm.2.1⟩
  have hyt := (hy x hx).continuousWithinAt.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, htI⟩)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let B := T.incrementBound L 1
  let C := gronwallBound 0 B 1 D
  have hC : 0 ≤ C := gronwallUnit_nonneg B hD
  let η := (ε / 3) / (C + 1)
  have hη : 0 < η := div_pos (by positivity) (by positivity)
  obtain ⟨δ, hδ, hcons⟩ := truncation_small hA hb hf hy hη
  have hnear := Metric.tendsto_nhds.mp hyt (ε / 3) (by positivity)
  have hinit := Metric.tendsto_nhds.mp hu ((ε / 3) / Real.exp (B * D)) (by positivity)
  have hone := hs.eventually_lt_const (zero_lt_one : (0 : ℝ) < 1)
  filter_upwards [hadm, hs.eventually_lt_const hδ, hone, hinit, hnear] with m hm hsmall h₁ he₀ hend
  obtain ⟨hm, hn, hc⟩ := hm
  have htr (k : ℕ) (hk : k < n m) : ‖T.truncation f y (a + k * step m) (step m)‖ ≤ η := by
    have hkn : (k + 1 : ℝ) * step m ≤ D := (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hk : (k + 1 : ℝ) ≤ n m) hm.le).trans hn
    have hk0 : 0 ≤ (k : ℝ) * step m := mul_nonneg (Nat.cast_nonneg _) hm.le
    apply (hcons _ ⟨by linarith, by linarith [hm]⟩ _ hm (by linarith [hkn]) hsmall (hc k hk)).le
  have herr := mesh_error_le (H := 1) hA hL hη.le (u m) (n m) ⟨hm, h₁.le⟩ hn hc htr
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

/-- **The increment of an explicit Runge–Kutta method is Lipschitz.** Let `E` be a real normed
space, let `x₀ ≤ X` be reals, and let `f : ℝ → E → E` be continuous on `[x₀, X] × E` with
`f t` `L`-Lipschitz for every `t ∈ [x₀, X]`. Let `T` be an explicit `s`-stage tableau
(`a i j = 0` for `i ≤ j`), with weights `b`, nodes `c` and stage derivatives
`kᵢ(t, y; h) = f (t + cᵢ h, Yᵢ)`, `Yᵢ = y + h ∑_{j<i} aᵢⱼ kⱼ`, increment
`Φ(t, y; h) = ∑ᵢ bᵢ kᵢ(t, y; h)` and trajectory `u_{n+1} = u_n + hΦ(x₀ + nh, u_n; h)`. Put
`β = maxᵢ ∑ⱼ |aᵢⱼ|` and `γ = ∑ᵢ |bᵢ|`. Then:

1. **Stage bound.** For `h ≥ 0` with every stage time `t + cᵢ h` in `[x₀, X]`, and all
   `y, z`, the zero-based stage `i` satisfies
   `‖kᵢ(t, y; h) - kᵢ(t, z; h)‖ ≤ L (1 + hLβ)^i ‖y - z‖`.
2. **Increment bound.** For `0 ≤ h ≤ h₀` with every stage time in `[x₀, X]`, and all `y, z`,
   `‖Φ(t, y; h) - Φ(t, z; h)‖ ≤ L_Φ ‖y - z‖`, where `L_Φ = Lγ(1 + h₀Lβ)^(s-1)`.
3. **Consistency and convergence.** If `∑ᵢ bᵢ = 1`, then `Φ(t, y; 0) = f(t, y)`; and if `y`
   solves `y' = f(t, y)` on `[x₀, X]` (derivatives within the interval), then for every
   `x ∈ [x₀, X]`, every sequence of steps `h_m → 0`, starting values `u_m → y(x₀)` and step
   counts `n_m` with `x₀ + n_m h_m → x`, such that eventually `h_m > 0`, `n_m h_m ≤ X - x₀`
   and all stage times of the first `n_m` steps lie in `[x₀, X]`, the computed values after
   `n_m` steps tend to `y(x)`.
4. **Order-`p` error bound.** If `K ≥ 0`, `0 < h ≤ h₀`, `nh ≤ X - x₀`, the stage times of the
   first `n` steps lie in `[x₀, X]`, and the truncation error
   `τ(x₀ + kh, h) = h⁻¹ (y(x₀ + (k + 1)h) - y(x₀ + kh)) - Φ(x₀ + kh, y(x₀ + kh); h)` has norm at
   most `Khᵖ` for every `k < n`, then starting from `y(x₀)` the global error after `n` steps
   is at most `(K / L_Φ) (exp (L_Φ (X - x₀)) - 1) hᵖ`, read as `K (X - x₀) hᵖ` when `L_Φ = 0`.

The stages are indexed from zero, so stage `i` here is stage `i + 1` of the source. Since `T`
is explicit, `β` is also the maximum over rows of the sums over earlier columns only.

Source: Endre Süli, *Numerical Solution of Ordinary Differential Equations*, §§2.3–2.4,
pp. 9–13: Theorem 4 (global error of a one-step method with a Lipschitz increment, (24)),
Definition 2 and (26) (consistency), Theorem 5 (convergence) and Definition 3 (order), for the
explicit family (29). The Lipschitz constant of the increment is derived here. -/
theorem lipschitz_increment_and_convergence (hA : T.IsExplicit) {x₀ X : ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc x₀ X ×ˢ univ))
    (hL : ∀ t ∈ Icc x₀ X, LipschitzWith L (f t)) :
    (∀ t h, 0 ≤ h → (∀ i, t + T.c i * h ∈ Icc x₀ X) → ∀ (y z : E) (i : Fin s),
      ‖T.stageField f t y h i - T.stageField f t z h i‖ ≤
        L * (1 + h * L * T.maxRowMass) ^ i.val * ‖y - z‖) ∧
    (∀ (h₀ : NNReal) (t h : ℝ), h ∈ Icc 0 (h₀ : ℝ) → (∀ i, t + T.c i * h ∈ Icc x₀ X) →
      ∀ y z : E, ‖T.increment f t y h - T.increment f t z h‖ ≤
        T.incrementBound L h₀ * ‖y - z‖) ∧
    (T.IsConsistent → (∀ t (y : E), T.increment f t y 0 = f t y) ∧
      ∀ y : ℝ → E, (∀ t ∈ Icc x₀ X, HasDerivWithinAt y (f t (y t)) (Icc x₀ X) t) →
      ∀ x ∈ Icc x₀ X, ∀ (step : ℕ → ℝ) (u : ℕ → E) (n : ℕ → ℕ),
        Tendsto step atTop (𝓝 0) → Tendsto u atTop (𝓝 (y x₀)) →
        Tendsto (fun m ↦ x₀ + n m * step m) atTop (𝓝 x) →
        (∀ᶠ m in atTop, 0 < step m ∧ n m * step m ≤ X - x₀ ∧
          ∀ k < n m, ∀ i, x₀ + k * step m + T.c i * step m ∈ Icc x₀ X) →
        Tendsto (fun m ↦ T.trajectory f x₀ (step m) (u m) (n m)) atTop (𝓝 (y x))) ∧
    (∀ (y : ℝ → E) (p : ℕ) (K : ℝ) (h₀ : NNReal) (h : ℝ) (n : ℕ), 0 ≤ K →
      h ∈ Ioc 0 (h₀ : ℝ) → n * h ≤ X - x₀ →
      (∀ k < n, ∀ i, x₀ + k * h + T.c i * h ∈ Icc x₀ X) →
      (∀ k < n, ‖T.truncation f y (x₀ + k * h) h‖ ≤ K * h ^ p) →
      ‖y (x₀ + n * h) - T.trajectory f x₀ h (y x₀) n‖ ≤
        if (T.incrementBound L h₀ : ℝ) = 0 then K * (X - x₀) * h ^ p
        else K / T.incrementBound L h₀ *
          (Real.exp (T.incrementBound L h₀ * (X - x₀)) - 1) * h ^ p) := by
  have hI : Icc x₀ (x₀ + (X - x₀)) = Icc x₀ X := congrArg (Icc x₀) (by ring)
  refine ⟨fun t h hh hc y z i ↦ norm_stageField_sub_le hA hh (fun i ↦ hL _ (hc i)) y z i,
    fun h₀ t h hh hc y z ↦ ?_, fun hb ↦ ⟨increment_zero hA hb f, ?_⟩, ?_⟩
  · have H := (lipschitzWith_increment (f := f) (t := t) hA hh
      (fun i ↦ hL _ (hc i))).dist_le_mul y z
    simpa only [dist_eq_norm] using H
  · intro y hy x hx step u n hs hu ht hadm
    rw [← hI] at hf hL hy hx hadm
    exact trajectory_tendsto hA hb hx hf hL hy hs hu ht hadm
  · intro y p K h₀ h n hK hh hn hc htr
    rw [← hI] at hL hc
    refine (global_error_le_of_order hA p hK hh n hn hL hc htr).trans (le_of_eq ?_)
    unfold gronwallBound
    split_ifs <;> ring

end MathlibExt.Analysis.ODE.ImplicitRungeKutta.ButcherTableau
