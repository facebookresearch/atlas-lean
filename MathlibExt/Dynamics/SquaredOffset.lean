/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-!
# Derivatives of a scalar equilibrium equation with a squared offset

Eliminating a variable that enters quadratically can give a scalar equation
`f x - (g x + d)² = 0`. At a zero of `g` the third state derivative detects
cubic contact, while the mixed derivative measures the effect of the offset.
-/

@[expose] public section

namespace SquaredOffset

/-- Let `f, g : ℝ → ℝ` be three times continuously differentiable at `a`, with `g a = 0`.
For `F(x,d) = f(x) - (g(x) + d)²`, the first three state derivatives at `(a,0)` are
`f′`, `f″ - 2(g′)²`, and `f‴ - 6g′g″`, respectively (all evaluated at `a`). The offset
and mixed derivatives there are `F_d = 0` and `F_xd = -2g′`.

Sources: Derived here by the Leibniz rule for the square; compare A. Franci, G. Drion and
R. Sepulchre, *An organizing center in a planar model of neuronal excitability*, §3,
Eqs. (4)–(8), https://doi.org/10.1137/120875016. -/
theorem derivatives_at_zero {f g : ℝ → ℝ} {a : ℝ}
    (hf : ContDiffAt ℝ 3 f a) (hg : ContDiffAt ℝ 3 g a) (hga : g a = 0) :
    let F := fun (d x : ℝ) => f x - (g x + d) ^ 2
    deriv (F 0) a = deriv f a ∧
      iteratedDeriv 2 (F 0) a = iteratedDeriv 2 f a - 2 * deriv g a ^ 2 ∧
      iteratedDeriv 3 (F 0) a = iteratedDeriv 3 f a - 6 * deriv g a * iteratedDeriv 2 g a ∧
      deriv (fun d => F d a) 0 = 0 ∧
      deriv (fun x => deriv (fun d => F d x) 0) a = -2 * deriv g a := by
  dsimp only
  have h (m : ℕ) (hm : m ≤ 3) :
      iteratedDeriv m (fun x => f x - (g x + 0) ^ 2) a = iteratedDeriv m f a -
        ∑ i ∈ Finset.range (m + 1),
          m.choose i * iteratedDeriv i g a * iteratedDeriv (m - i) g a := by
    have hf' : ContDiffAt ℝ m f a := hf.of_le (by exact_mod_cast hm)
    have hg' : ContDiffAt ℝ m g a := hg.of_le (by exact_mod_cast hm)
    simp only [add_zero, pow_two]
    rw [iteratedDeriv_fun_sub hf' (hg'.mul hg'), iteratedDeriv_fun_mul hg' hg']
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  norm_num [Finset.sum_range_succ, Nat.choose, hga] at h₁ h₂ h₃
  have hd (x : ℝ) : deriv (fun d => f x - (g x + d) ^ 2) 0 = -2 * g x := by
    have D := ((((hasDerivAt_id (0 : ℝ)).const_add (g x)).pow 2).const_sub (f x)).deriv
    exact D.trans (by dsimp; ring)
  have hg' := (hg.differentiableAt (by norm_num)).hasDerivAt
  refine ⟨by simpa using h₁, ?_, ?_, (hd a).trans (by rw [hga, mul_zero]), ?_⟩
  · simpa only [add_zero] using h₂.trans (by ring)
  · simpa only [add_zero] using h₃.trans (by ring)
  · simp_rw [hd]
    exact (hg'.const_mul (-2)).deriv

end SquaredOffset
