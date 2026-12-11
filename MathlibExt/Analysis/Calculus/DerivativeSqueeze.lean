/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt

/-!
# First derivatives from bounds on function values

First-order estimates suffice even when a factor need not be continuous or differentiable.
Source: Jiří Lebl, *Basic Analysis I*, v6.3, §4.1, Exercises 4.1.11–4.1.13, p. 160.
-/

public section

open Filter Set Topology Asymptotics

namespace RealAnalysis

/-- **A bounded multiplier preserves a zero first derivative at a zero.** Let $f,g$ be real
functions, $S\subseteq\mathbb R$ and $c\in\mathbb R$. Suppose $f$ is bounded on $S$,
$g(c)=0$, and $g$ has derivative zero at $c$ relative to $S$. Then $fg$ also has derivative
zero there relative to $S$.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis I*,
v6.3](https://www.jirka.org/ra/), §4.1, Exercise 4.1.11, p. 160. The exercise asks for
differentiability on an interval at a point of it; the arbitrary-set form and the derivative value
are derived here. -/
theorem hasDerivWithinAt_zero_mul_of_bounded {f g : ℝ → ℝ} {S : Set ℝ} {c M : ℝ}
    (hb : ∀ x ∈ S, |f x| ≤ M) (hg : g c = 0) (hd : HasDerivWithinAt g 0 S c) :
    HasDerivWithinAt (fun x => f x * g x) 0 S c := by
  have hf : f =O[𝓝[S] c] (fun _ => (1 : ℝ)) := by
    apply IsBigO.of_bound M
    filter_upwards [self_mem_nhdsWithin] with x hx using by simpa using hb x hx
  have hg' : g =o[𝓝[S] c] (fun x => x - c) := by simpa [hg] using hd.isLittleO
  exact .of_isLittleO (by simpa [hg] using hf.mul_isLittleO hg')

/-- **Squeezing a derivative between matching first-order bounds.** Let $h,f,g$ be real
functions with $h\le f\le g$ on $S\subseteq\mathbb R$ and $h(c)=f(c)=g(c)$ for a real $c$.
If $h$ and $g$ have the same derivative $D$ relative to $S$ at $c$, then $f$ has derivative
$D$ there relative to $S$.

Source: Jiří Lebl, [*Basic Analysis I*, v6.3](https://www.jirka.org/ra/), §4.1, Exercise 4.1.12
(posed as an exercise), p. 160, asks for the result on an interval at one of its points; the
arbitrary-set form is derived here. -/
theorem hasDerivWithinAt_of_sandwich {h f g : ℝ → ℝ} {S : Set ℝ} {c D : ℝ}
    (hle : ∀ x ∈ S, h x ≤ f x) (hge : ∀ x ∈ S, f x ≤ g x)
    (hval : h c = f c) (gval : g c = f c)
    (hh : HasDerivWithinAt h D S c) (hg : HasDerivWithinAt g D S c) : HasDerivWithinAt f D S c := by
  apply HasDerivWithinAt.of_isLittleO
  refine isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [isLittleO_iff.mp hh.isLittleO hε, isLittleO_iff.mp hg.isLittleO hε,
    self_mem_nhdsWithin] with x hx1 hx2 hxS
  simp only [Real.norm_eq_abs, smul_eq_mul, hval, gval, abs_le] at hx1 hx2 ⊢
  exact ⟨hx1.1.trans (by linarith [hle x hxS]), (by linarith [hge x hxS] : _ ≤ _).trans hx2.2⟩

/-- **Squaring a linearly bounded function at the origin.** On $(-1,1)$ suppose that $f(x)=xh(x)$
for a real function $h$ bounded there. Then $x\mapsto f(x)^2$ has derivative zero at $0$.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis I*,
v6.3](https://www.jirka.org/ra/), §4.1, Exercise 4.1.13(a), p. 160. -/
theorem hasDerivAt_sq_zero_of_eq_mul_bounded {f h : ℝ → ℝ} {M : ℝ}
    (heq : ∀ x ∈ Ioo (-1 : ℝ) 1, f x = x * h x) (hb : ∀ x ∈ Ioo (-1 : ℝ) 1, |h x| ≤ M) :
    HasDerivAt (fun x => f x ^ 2) 0 0 := by
  have hz : (0 : ℝ) ∈ Ioo (-1) 1 := by constructor <;> norm_num
  have hsq : HasDerivWithinAt (fun x : ℝ => x ^ 2) 0 (Ioo (-1) 1) 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt (s := Ioo (-1 : ℝ) 1)
  have hd := hasDerivWithinAt_zero_mul_of_bounded (f := fun x => h x ^ 2) (M := M ^ 2)
    (g := fun x => x ^ 2) (S := Ioo (-1) 1) (c := 0)
    (fun x hx => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb x hx) 2)
    (by norm_num : (0 : ℝ) ^ 2 = 0) hsq
  exact (hd.congr (fun x hx => by rw [heq x hx]; ring) (by rw [heq 0 hz]; ring)).hasDerivAt
    (isOpen_Ioo.mem_nhds hz)

/-- **Continuity alone does not ensure differentiability of the square.** There exists a real
function $f$, continuous on $(-1,1)$ with $f(0)=0$, such that $x\mapsto f(x)^2$ is not
differentiable at $0$.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis I*,
v6.3](https://www.jirka.org/ra/), §4.1, Exercise 4.1.13(b), p. 160. -/
theorem exists_continuousOn_not_differentiableAt_sq_zero :
    ∃ f : ℝ → ℝ, ContinuousOn f (Ioo (-1) 1) ∧ f 0 = 0 ∧
      ¬ DifferentiableAt ℝ (fun x => f x ^ 2) 0 := by
  refine ⟨fun x => √|x|, (Real.continuous_sqrt.comp continuous_abs).continuousOn, by simp, ?_⟩
  simpa only [Real.sq_sqrt (abs_nonneg _)] using not_differentiableAt_abs_zero

end RealAnalysis
