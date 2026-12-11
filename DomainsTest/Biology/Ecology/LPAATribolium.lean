/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.LPAATribolium

/-! Tests for the LPAA model of flour beetle populations. With $b = 4$, mortalities $1/2$ and
$c_1 = c_2 = 1$, one step sends $(1, 2, 3, 0)$ to $(0, 1/2, 1, 3)$, $R_0 = 2$, the extinction
state is not Lyapunov stable, the positive equilibrium has $A_2^* = \ln 2 / 2$ and is locally
asymptotically stable, and the orbit of $(1, 0, 0, 0)$ tends to it. With $b = 1$ instead,
$R_0 = 1/2$ and the extinction state is locally asymptotically stable and attracts every
nonnegative orbit. The invariant box needs its
nonnegativity condition: with $b = 4e$, mortalities $1/2$, $c_1 = c_2 = 1$ and $K = 0$ the state
$(0, 0, 1, -4)$ meets the four upper bounds, and its image does not. -/

@[expose] public section

namespace DomainsTest.Biology.Ecology.LPAATribolium

open Domains.Biology.Ecology.LPAATribolium
open MathlibExt.Dynamics.FixedPointStability
open Real Filter Topology Set Function

/-- One step from $(1, 2, 3, 0)$ with $b = 4$, mortalities $1/2$ and $c_1 = c_2 = 1$. -/
example : lpaaMap 4 (1 / 2) (1 / 2) (1 / 2) 1 1 ![1, 2, 3, 0] = ![0, 1 / 2, 1, 3] := by
  funext i
  fin_cases i <;> simp [lpaaMap] <;> norm_num

/-- With $b = 1$, $R_0 = 1/2 < 1$: the extinction state is locally asymptotically stable on the
nonnegative orthant and attracts every orbit that starts there. -/
example : IsLocallyAsymptoticallyStableOn (lpaaMap 1 (1 / 2) (1 / 2) (1 / 2) 1 1)
      {x | ∀ i, 0 ≤ x i} 0 ∧
    ∀ y ∈ {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i},
      Tendsto (fun n : ℕ => (lpaaMap 1 (1 / 2) (1 / 2) (1 / 2) 1 1)^[n] y) atTop (𝓝 0) :=
  (lpaaMap_extinction (R₀ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 (by norm_num)

/-- With $b = 4$, $R_0 = 2 > 1$: the extinction state is not Lyapunov stable. -/
example : ¬ IsLyapunovStableOn (lpaaMap 4 (1 / 2) (1 / 2) (1 / 2) 1 1) {x | ∀ i, 0 ≤ x i} 0 :=
  (lpaaMap_extinction (R₀ := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

/-- With $b = 4$, the positive equilibrium, with $A_2^* = \ln 2 / 2$, is a fixed point. -/
example : lpaaMap 4 (1 / 2) (1 / 2) (1 / 2) 1 1
      ![4 * (log 2 / 2) * exp (-(1 * (log 2 / 2))),
        (1 - 1 / 2) * (4 * (log 2 / 2) * exp (-(1 * (log 2 / 2)))),
        1 / 2 * (log 2 / 2) * exp (1 * (log 2 / 2)), log 2 / 2] =
    ![4 * (log 2 / 2) * exp (-(1 * (log 2 / 2))),
      (1 - 1 / 2) * (4 * (log 2 / 2) * exp (-(1 * (log 2 / 2)))),
      1 / 2 * (log 2 / 2) * exp (1 * (log 2 / 2)), log 2 / 2] :=
  ((lpaaMap_eq_self_iff (R₀ := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).1 _).2 (Or.inr rfl)

/-- With $b = 4$, the zero state and the positive equilibrium are the only fixed points. -/
example (x : Fin 4 → ℝ) (hx : lpaaMap 4 (1 / 2) (1 / 2) (1 / 2) 1 1 x = x) (hx3 : x 3 ≠ 0) :
    x 3 = log 2 / 2 := by
  rcases ((lpaaMap_eq_self_iff (R₀ := 2) (a := log 2 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 x).1 hx with h | h
  · exact absurd (by rw [h]; rfl) hx3
  · rw [h]; rfl

/-- With $b = 4$, $1 < R_0 = 2 < e^2$, and the positive equilibrium is locally asymptotically
stable. -/
example : IsLocallyAsymptoticallyStableOn (lpaaMap 4 (1 / 2) (1 / 2) (1 / 2) 1 1) univ
    ![4 * (log 2 / 2) * exp (-(1 * (log 2 / 2))),
      (1 - 1 / 2) * (4 * (log 2 / 2) * exp (-(1 * (log 2 / 2)))),
      1 / 2 * (log 2 / 2) * exp (1 * (log 2 / 2)), log 2 / 2] := by
  have h2 : (2 : ℝ) < exp 2 := by linarith [add_one_lt_exp (two_ne_zero' ℝ)]
  refine isLocallyAsymptoticallyStableOn_lpaaMap (R₀ := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    (by norm_num)
  rw [show (1 : ℝ) + 1 / 1 = 2 by norm_num, show (1 - 1 / 2 : ℝ) / (1 / 2) * 2 = 2 by norm_num,
    min_self]
  exact h2

/-- With $b = 4$, $1 < R_0 = 2 < e = \min\{e, e c_1 (1 - \mu_a) / (c_2 \mu_a)\}$, and the orbit of
$(1, 0, 0, 0)$ tends to the positive equilibrium. -/
example : Tendsto (fun n : ℕ => (lpaaMap 4 (1 / 2) (1 / 2) (1 / 2) 1 1)^[n] ![1, 0, 0, 0]) atTop
    (𝓝 ![4 * (log 2 / 2) * exp (-(1 * (log 2 / 2))),
      (1 - 1 / 2) * (4 * (log 2 / 2) * exp (-(1 * (log 2 / 2)))),
      1 / 2 * (log 2 / 2) * exp (1 * (log 2 / 2)), log 2 / 2]) := by
  have h2 : (2 : ℝ) < exp 1 := by linarith [add_one_lt_exp (one_ne_zero' ℝ)]
  refine (lpaaMap_global_stability (R₀ := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num)).2
    ![1, 0, 0, 0] ?_ ?_
  · rw [show exp 1 * 1 * (1 - 1 / 2) / (1 * (1 / 2)) = exp 1 by field_simp; ring, min_self]
    exact h2
  · intro i
    fin_cases i <;> simp
  · intro h
    have := congrFun h 0
    simp at this

/-- The invariant box needs nonnegativity: with $b = 4e$, mortalities $1/2$, $c_1 = c_2 = 1$ and
$K = 0$, the bounds are $\hat L = 4$, $\hat P = 2$, $\hat A_1 = 1$ and $2$ for $A_2$; the state
$(0, 0, 1, -4)$ meets them, and the $A_2$ coordinate of its image, $e^4 - 2$, exceeds $2$. -/
example : (0 : ℝ) ≤ 4 * exp 1 / (exp 1 * 1) ∧ (0 : ℝ) ≤ (1 - 1 / 2) * (4 * exp 1 / (exp 1 * 1)) ∧
    (1 : ℝ) ≤ (1 - 1 / 2) * ((1 - 1 / 2) * (4 * exp 1 / (exp 1 * 1))) ∧
    (-4 : ℝ) ≤ (1 - 1 / 2) * ((1 - 1 / 2) * (4 * exp 1 / (exp 1 * 1))) / (1 / 2) + 0 ∧
    (1 - 1 / 2) * ((1 - 1 / 2) * (4 * exp 1 / (exp 1 * 1))) / (1 / 2) + 0 <
      lpaaMap (4 * exp 1) (1 / 2) (1 / 2) (1 / 2) 1 1 ![0, 0, 1, -4] 3 := by
  have he : 4 * exp 1 / (exp 1 * 1) = 4 := by field_simp
  have h4 : (5 : ℝ) < exp 4 := by linarith [add_one_lt_exp (four_ne_zero' ℝ)]
  simp only [he]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp [lpaaMap]
  norm_num
  linarith

end DomainsTest.Biology.Ecology.LPAATribolium
