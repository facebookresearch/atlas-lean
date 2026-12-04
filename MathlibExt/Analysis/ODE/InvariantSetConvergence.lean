/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Interval.Set.Defs

/-!
# Finite-horizon convergence of a step map on an invariant set

A step map `Φ` approximates a trajectory `x` of `x' = F x` on `[0, H]`. Unlike
`MathlibExt.Analysis.ODE.OneStepMethod.norm_sub_le_of_lipschitzWith`, the field `F` need only be
Lipschitz on a set `S` that `Φ` maps into itself and that contains the trajectory, as for a
polynomial field on a compact simplex. The step is compared with the Euler step `p + h • F p`
through its local defect rather than written in increment form.

## Main results

* `le_exp_mul_of_le_one_add_mul`: the recursion `u (k + 1) ≤ (1 + L h) u k + δ` for `k < N`
  gives `u k ≤ exp (L h k) (u 0 + k δ)` for `k ≤ N`.
* `norm_iterate_sub_le_of_defect`: if `F` is `K`-Lipschitz on `S`, the step has local
  defect `‖Φ p - p - h • F p‖ ≤ Cs h²` on `S`, and the trajectory has local defect
  `‖x (t + h) - x t - h • F (x t)‖ ≤ Cx h²`, then
  `‖Φ^[k] y₀ - x (k h)‖ ≤ exp (K H) (‖y₀ - x 0‖ + (Cs + Cx) H h)` whenever `k h ≤ H`.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I*, 2nd ed.,
  Section II.3.
-/

@[expose] public section

open Set Real

namespace MathlibExt.Analysis.ODE.OneStepMethod

/-- One-step error recursion to the exponential Grönwall bound, for steps `k ≤ N`. Mathlib's
`discrete_gronwall` needs the recursion at every index from the start; here it holds only for
`k < N`, as for a mesh on a finite horizon. -/
theorem le_exp_mul_of_le_one_add_mul {u : ℕ → ℝ} {L h δ : ℝ} {N : ℕ} (hL : 0 ≤ L * h)
    (hδ : 0 ≤ δ) (hnn : ∀ k ≤ N, 0 ≤ u k) (hu : ∀ k < N, u (k + 1) ≤ (1 + L * h) * u k + δ) :
    ∀ k ≤ N, u k ≤ exp (L * h * k) * (u 0 + k * δ) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have ih := ih (Nat.le_of_succ_le hk)
    have h1 : 1 + L * h ≤ exp (L * h) := by linarith [add_one_le_exp (L * h)]
    have hu0 := hnn 0 (Nat.zero_le N)
    have huk := hnn k (by omega)
    have hE : 0 ≤ u 0 + k * δ := add_nonneg hu0 (mul_nonneg k.cast_nonneg hδ)
    have hexp1 : 1 ≤ exp (L * h * (k + 1)) := one_le_exp (mul_nonneg hL (by positivity))
    push_cast
    calc u (k + 1) ≤ (1 + L * h) * u k + δ := hu k hk
      _ ≤ exp (L * h) * (exp (L * h * k) * (u 0 + k * δ)) + exp (L * h * (k + 1)) * δ := by
          have a1 : (1 + L * h) * u k ≤ exp (L * h) * (exp (L * h * k) * (u 0 + k * δ)) :=
            mul_le_mul h1 ih huk (exp_pos _).le
          have a2 : δ ≤ exp (L * h * (k + 1)) * δ := le_mul_of_one_le_left hδ hexp1
          linarith
      _ = exp (L * h * (k + 1)) * (u 0 + (k + 1) * δ) := by
          rw [← mul_assoc, ← exp_add]
          ring_nf

/-- **Uniform finite-horizon consistency (abstract form).** Let a step map `Φ` on a normed space
map a set `S` into itself, and let a field `F` satisfy `‖F p - F q‖ ≤ K ‖p - q‖` on `S`
(nothing is assumed of `F` off `S`, and `F` need not map `S` into itself). Suppose the step has
local defect `‖Φ p - p - h • F p‖ ≤ Cs h²` on `S`, and the exact samples `x t` of a trajectory on
`[0, H]` stay in `S` and have local defect `‖x (t + h) - x t - h • F (x t)‖ ≤ Cx h²`. Then for
every `k` with `k h ≤ H`,
`‖Φ^[k] y₀ - x (k h)‖ ≤ exp (K H) (‖y₀ - x 0‖ + (Cs + Cx) H h)`. -/
theorem norm_iterate_sub_le_of_defect {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    [NormSMulClass ℝ X] {S : Set X} {Φ F : X → X} {x : ℝ → X} {K Cs Cx H h : ℝ}
    (hK : 0 ≤ K) (hCs : 0 ≤ Cs) (hCx : 0 ≤ Cx) (hh : 0 < h)
    (hΦS : ∀ p ∈ S, Φ p ∈ S)
    (hF : ∀ p ∈ S, ∀ q ∈ S, ‖F p - F q‖ ≤ K * ‖p - q‖)
    (hΦ : ∀ p ∈ S, ‖Φ p - p - h • F p‖ ≤ Cs * h ^ 2)
    (hxS : ∀ t ∈ Icc 0 H, x t ∈ S)
    (hx : ∀ t, 0 ≤ t → t + h ≤ H → ‖x (t + h) - x t - h • F (x t)‖ ≤ Cx * h ^ 2)
    {y₀ : X} (hy₀ : y₀ ∈ S) {k : ℕ} (hk : k * h ≤ H) :
    ‖Φ^[k] y₀ - x (k * h)‖ ≤ exp (K * H) * (‖y₀ - x 0‖ + (Cs + Cx) * H * h) := by
  have hyS : ∀ j, Φ^[j] y₀ ∈ S := fun j => by
    induction j with
    | zero => exact hy₀
    | succ j ih => rw [Function.iterate_succ_apply']; exact hΦS _ ih
  have hH : 0 ≤ H := le_trans (mul_nonneg k.cast_nonneg hh.le) hk
  set u : ℕ → ℝ := fun j => ‖Φ^[j] y₀ - x (j * h)‖ with hu_def
  have hstep : ∀ j < k, u (j + 1) ≤ (1 + K * h) * u j + (Cs + Cx) * h ^ 2 := by
    intro j hj
    have hjh : (j : ℝ) * h + h ≤ H := by
      have : ((j : ℝ) + 1) * h ≤ k * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh.le
      linarith
    have hj0 : 0 ≤ (j : ℝ) * h := mul_nonneg j.cast_nonneg hh.le
    have hxj : x (j * h) ∈ S := hxS _ ⟨hj0, by linarith⟩
    set y := Φ^[j] y₀
    set z := x (j * h)
    have hsplit : Φ^[j + 1] y₀ - x ((j + 1 : ℕ) * h) =
        (Φ y - y - h • F y) + ((y - z) + h • (F y - F z)) -
          (x (j * h + h) - z - h • F z) := by
      rw [Function.iterate_succ_apply', show ((j + 1 : ℕ) : ℝ) * h = j * h + h by push_cast; ring,
        smul_sub]
      abel
    calc u (j + 1) = ‖(Φ y - y - h • F y) + ((y - z) + h • (F y - F z)) -
          (x (j * h + h) - z - h • F z)‖ := by rw [hu_def]; dsimp only; rw [hsplit]
      _ ≤ ‖Φ y - y - h • F y‖ + (‖y - z‖ + h * ‖F y - F z‖) +
          ‖x (j * h + h) - z - h • F z‖ := by
          have e1 := norm_sub_le (Φ y - y - h • F y + (y - z + h • (F y - F z)))
            (x (j * h + h) - z - h • F z)
          have e2 := norm_add_le (Φ y - y - h • F y) (y - z + h • (F y - F z))
          have e3 := norm_add_le (y - z) (h • (F y - F z))
          rw [norm_smul, Real.norm_of_nonneg hh.le] at e3
          linarith
      _ ≤ Cs * h ^ 2 + (‖y - z‖ + h * (K * ‖y - z‖)) + Cx * h ^ 2 := by
          gcongr
          · exact hΦ y (hyS j)
          · exact hF y (hyS j) z hxj
          · exact hx _ hj0 hjh
      _ = (1 + K * h) * u j + (Cs + Cx) * h ^ 2 := by rw [hu_def]; ring
  have hbound := le_exp_mul_of_le_one_add_mul (u := u) (mul_nonneg hK hh.le)
    (mul_nonneg (add_nonneg hCs hCx) (sq_nonneg h)) (fun _ _ => norm_nonneg _) hstep k le_rfl
  simp only [hu_def, Function.iterate_zero_apply, Nat.cast_zero, zero_mul] at hbound
  refine hbound.trans ?_
  have hkH : K * h * k ≤ K * H := by
    rw [mul_assoc, mul_comm h]; exact mul_le_mul_of_nonneg_left hk hK
  have hkδ : (k : ℝ) * ((Cs + Cx) * h ^ 2) ≤ (Cs + Cx) * H * h := by
    have : (k : ℝ) * ((Cs + Cx) * h ^ 2) = (Cs + Cx) * h * (k * h) := by ring
    rw [this, show (Cs + Cx) * H * h = (Cs + Cx) * h * H by ring]
    exact mul_le_mul_of_nonneg_left hk (mul_nonneg (add_nonneg hCs hCx) hh.le)
  gcongr

end MathlibExt.Analysis.ODE.OneStepMethod
