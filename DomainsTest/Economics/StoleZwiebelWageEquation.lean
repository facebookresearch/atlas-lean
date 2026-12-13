/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.StoleZwiebelWageEquation
import Mathlib.Tactic.NormNum

/-!
# The Stole–Zwiebel wage with linear production

With linear production ($\alpha = 1$) the closed-form wage does not depend on employment: it is
the constant $\eta (p x + \beta f c / q) + (1 - \eta) b$, which the source notes is the
discrete-time analogue of the Mortensen–Pissarides wage. The examples check this reduction, read
off the theorem that the constant wage satisfies the wage-bill boundary condition, and use the
uniqueness clause to show that no other differentiable schedule solves the equation with the
boundary condition.
-/

namespace DomainsTest.Economics.StoleZwiebelWageEquation

open Set
open Domains.Economics.StoleZwiebelWage MathlibExt.Economics.StoleZwiebelWageWanted

/-- With $\alpha = 1$ the closed-form schedule is the constant
$\eta (p x + \beta f c / q) + (1 - \eta) b$. -/
example (p x c q f b β η n : ℝ) :
    η * (p * x * 1 * n ^ ((1 : ℝ) - 1) / (1 - η * (1 - 1)) + β * f * c / q) + (1 - η) * b =
      η * (p * x + β * f * c / q) + (1 - η) * b := by
  norm_num

/-- With $\alpha = 1$ the constant wage satisfies the wage-bill boundary condition. -/
example (p x c q f b β η : ℝ) (hp : 0 < p) (hx : 0 < x) (hc : 0 ≤ c) (hq : q ∈ Ioo 0 1)
    (hf : f ∈ Icc 0 1) (hβ : β ∈ Ioo 0 1) (hη : η ∈ Ioc 0 1) :
    satisfiesWageBillBoundary fun _ => η * (p * x + β * f * c / q) + (1 - η) * b := by
  obtain ⟨hF_diff, hF_pos, hF_conc, hwstar, hsol, -⟩ :=
    stoleZwiebelWage_cobbDouglas p x c q f b β η 1 hp hx hc hq hf hβ hη ⟨one_pos, le_rfl⟩
  have h := ((stoleZwiebelWageEquation _ _ _ _ _ _ _ _ _ _ hp hx hF_diff hF_pos hF_conc hc hq hf
    hβ hη hwstar).2.mp hsol).2
  convert h using 2 with n
  norm_num

/-- With $\alpha = 1$, a schedule that is differentiable on $(0, \infty)$, solves the equation and
satisfies the boundary condition is the constant wage at every positive employment level. -/
example (p x c q f b β η : ℝ) (hp : 0 < p) (hx : 0 < x) (hc : 0 ≤ c) (hq : q ∈ Ioo 0 1)
    (hf : f ∈ Icc 0 1) (hβ : β ∈ Ioo 0 1) (hη : η ∈ Ioc 0 1) (w : ℝ → ℝ)
    (hw : DifferentiableOn ℝ w (Ioi 0))
    (heq : ∀ n ∈ Ioi 0, w n = η * (p * x * deriv (fun m : ℝ => m ^ (1 : ℝ)) n - deriv w n * n +
      β * f * c / q) + (1 - η) * b)
    (hbound : satisfiesWageBillBoundary w) (n : ℝ) (hn : 0 < n) :
    w n = η * (p * x + β * f * c / q) + (1 - η) * b := by
  obtain ⟨hF_diff, hF_pos, hF_conc, -, -, huniq⟩ :=
    stoleZwiebelWage_cobbDouglas p x c q f b β η 1 hp hx hc hq hf hβ hη ⟨one_pos, le_rfl⟩
  have hsol := (stoleZwiebelWageEquation p x c q f b β η _ w hp hx hF_diff hF_pos hF_conc hc hq
    hf hβ hη hw).2.mpr ⟨heq, hbound⟩
  rw [huniq w hw hsol hn]
  norm_num

end DomainsTest.Economics.StoleZwiebelWageEquation
