/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import MathlibExt.Analysis.ODE.OneStepStability

/-!
# Global error of a one-step method from its local defect

Let $y$ take values in a real normed space, and consider the uniform mesh on
$[t_0,t_0+D]$ with $D \ge 0$ and $0 < h \le h_0$. Assume that the increment is $L$-Lipschitz
in the state, with the same $L \ge 0$ for every time in the interval and every allowed step size.
If every step ending in the interval satisfies the numerical update and has local defect of norm
at most $Ch^2$, with $C \ge 0$, the exact samples form a perturbed run. The weighted perturbation
bound controls both the propagated initial mismatch and the accumulated defects.

For an exact start, the initial term vanishes; if the same $C$ works across step sizes, the
mesh error is uniformly first-order in $h$.
For explicit Euler the increment is independent of the step size and equals the vector field
at the left endpoint. For a $C^2$ solution on the compact time interval, the derivative is
Lipschitz there, giving a quadratic defect by the mean value inequality applied to the solution
minus its linear approximation. `ODE.exists_explicitEuler_localTruncationError_le` in
`MathlibExt.Analysis.ODE.ExplicitEuler` gives a uniform quadratic bound in the smooth-field
setting; the theorem here assumes the defect bound directly.

## References

* Endre Süli, *Numerical Solution of Ordinary Differential Equations*, Mathematical Institute,
  University of Oxford, lecture notes dated March 2, 2022, §2.3, equations (22)–(23) and
  Theorem 4, pp. 9–10. https://people.maths.ox.ac.uk/suli/nsodes.pdf
* `MathlibExt.Analysis.ODE.OneStepMethod.norm_sub_le_of_lipschitzWith` supplies the weighted
  perturbation estimate for a general mesh.
-/

public section

namespace ODE

open Set

/-- **Global error of a one-step method from its local defect.** In a real normed space, let
$y$ be a reference trajectory on $[t_0,t_0+D]$, with $D \ge 0$. Suppose the increment
$\Psi(t,\cdot;s)$ is $L$-Lipschitz for every $t$ in that interval and every $0 < s \le h_0$,
where $L \ge 0$. Fix $0 < h \le h_0$ and set $t_k = t_0 + kh$. For each step with
$(k+1)h \le D$, suppose the iterates satisfy $Y_{k+1} = Y_k + h \Psi(t_k,Y_k;h)$ and the
local defect has norm $\|y(t_{k+1}) - y(t_k) - h \Psi(t_k,y(t_k);h)\| \le C h^2$,
where $C \ge 0$. Then, for every $n$ with $nh \le D$,
$\|y(t_n)-Y_n\| \le e^{LD}\|y(t_0)-Y_0\| + C D e^{LD}h$.
In particular, for an exact start the bound is $C D e^{LD}h$ at every mesh point in the horizon.
No values off the time interval or iterates past the horizon are used. The bound includes
$D=0$, $C=0$, and $L=0$.

This is the uniform-horizon, real normed-space estimate from the error recursion in
Endre Süli, *Numerical Solution of Ordinary Differential Equations*, §2.3,
equations (22)–(23) and Theorem 4, pp. 9–10; the defect is $h$ times the truncation error (23).
-/
theorem one_step_global_error_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℝ → E} {Ψ : ℝ → E → ℝ → E} {Y : ℕ → E} {t₀ D h₀ h C : ℝ} {L : NNReal}
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hh : h ∈ Ioc 0 h₀)
    (hlip : ∀ t ∈ Icc t₀ (t₀ + D), ∀ s ∈ Ioc 0 h₀, LipschitzWith L (fun u ↦ Ψ t u s))
    (hY : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * h ≤ D →
      Y (k + 1) = Y k + h • Ψ (t₀ + (k : ℝ) * h) (Y k) h)
    (hdefect : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * h ≤ D →
      ‖y (t₀ + ((k + 1 : ℕ) : ℝ) * h) - y (t₀ + (k : ℝ) * h) -
        h • Ψ (t₀ + (k : ℝ) * h) (y (t₀ + (k : ℝ) * h)) h‖ ≤ C * h ^ 2)
    (n : ℕ) (hn : (n : ℝ) * h ≤ D) :
    ‖y (t₀ + (n : ℝ) * h) - Y n‖ ≤
      Real.exp ((L : ℝ) * D) * ‖y t₀ - Y 0‖ + C * D * Real.exp ((L : ℝ) * D) * h := by
  let t : ℕ → ℝ := fun k ↦ t₀ + (k : ℝ) * h
  let z : ℕ → E := fun k ↦ y (t k)
  let δ : ℕ → E := fun k ↦ z k - z (k - 1) - h • Ψ (t (k - 1)) (z (k - 1)) h
  have ht₀ : t 0 = t₀ := by simp [t]
  have htmono : Monotone t := fun i j hij ↦
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hh.1.le)
  have htmem : ∀ k ≤ n, t k ∈ Icc t₀ (t₀ + D) := fun k hk ↦
    ⟨ht₀ ▸ htmono (Nat.zero_le k), (htmono hk).trans (add_le_add le_rfl hn)⟩
  have hstep : ∀ k, t (k + 1) - t k = h := by
    intro k
    simp only [t, Nat.cast_add, Nat.cast_one]
    ring
  have hstep_le : ∀ k : ℕ, k < n → ((k + 1 : ℕ) : ℝ) * h ≤ D := by
    intro k hk
    exact le_of_add_le_add_left ((htmem (k + 1) hk).2)
  have hYstep : ∀ k < n,
      Y (k + 1) = Y k + (t (k + 1) - t k) • Ψ (t k) (Y k) (t (k + 1) - t k) := by
    intro k hk
    rw [hstep]
    exact hY k (hstep_le k hk)
  have hzstep : ∀ k < n,
      z (k + 1) = z k + (t (k + 1) - t k) • Ψ (t k) (z k) (t (k + 1) - t k) + δ (k + 1) := by
    intro k _
    simp only [hstep, δ, Nat.add_sub_cancel]
    abel
  have hstable := MathlibExt.Analysis.ODE.OneStepMethod.norm_sub_le_of_lipschitzWith
    (J := n) (t := t) (Φ := Ψ) (L := L)
    (fun k _ ↦ htmono (Nat.le_succ k))
    (fun k hk ↦ by
      rw [hstep]
      exact hlip (t k) (htmem k hk.le) h hh) hYstep hzstep n le_rfl
  let a := Real.exp ((L : ℝ) * (t n - t₀))
  have hexp : ∀ k ≤ n, Real.exp ((L : ℝ) * (t n - t k)) ≤ a := by
    intro k hk
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (htmem k hk).1 _) L.coe_nonneg)
  have hsum : (∑ k ∈ Finset.Icc 1 n, Real.exp ((L : ℝ) * (t n - t k)) * ‖δ k‖) ≤
      (n : ℝ) * (C * h ^ 2) * a := by
    calc
      _ ≤ ∑ _k ∈ Finset.Icc 1 n, a * (C * h ^ 2) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        obtain ⟨hk₁, hkn⟩ := Finset.mem_Icc.mp hk
        refine mul_le_mul (hexp k hkn) ?_ (norm_nonneg _) (Real.exp_pos _).le
        have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk₁
        have hkn' : k - 1 < n := by omega
        simpa only [hk', t, z, δ] using hdefect (k - 1) (hstep_le (k - 1) hkn')
      _ = _ := by
        simp [Nat.card_Icc, nsmul_eq_mul]
        ring
  have ha : a ≤ Real.exp ((L : ℝ) * D) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by simpa [t] using hn) L.coe_nonneg
  have htotal : (n : ℝ) * (C * h ^ 2) ≤ C * D * h := by
    calc
      _ = C * ((n : ℝ) * h) * h := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hC) hh.1.le
  change ‖z n - Y n‖ ≤ _
  calc
    ‖z n - Y n‖ ≤ a * ‖y t₀ - Y 0‖ +
        ∑ k ∈ Finset.Icc 1 n, Real.exp ((L : ℝ) * (t n - t k)) * ‖δ k‖ := by
      rw [norm_sub_rev (z n) (Y n), norm_sub_rev (y t₀) (Y 0)]
      simpa only [a, ht₀, show z 0 = y t₀ from congrArg y ht₀] using hstable
    _ ≤ Real.exp ((L : ℝ) * D) * ‖y t₀ - Y 0‖ +
        (C * D * h) * Real.exp ((L : ℝ) * D) :=
      add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
        (hsum.trans (mul_le_mul htotal ha (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg hC hD) hh.1.le)))
    _ = _ := by ring

end ODE
