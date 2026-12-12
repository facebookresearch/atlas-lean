/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.ExplicitRungeKuttaIncrement

/-!
# The increment of an explicit Runge–Kutta method is Lipschitz

The stage and increment Lipschitz bounds, consistency, convergence and the order-`p` global
error bound for an explicit Runge–Kutta method, in one statement. The parts are proved in
`MathlibExt.Analysis.ODE.ExplicitRungeKuttaIncrement`.

## References

* Endre Süli, *Numerical Solution of Ordinary Differential Equations*, University of Oxford,
  §§2.3–2.4, pp. 9–13: Theorems 4–5, Definitions 2–3 and (29).
  <https://people.maths.ox.ac.uk/suli/nsodes.pdf>
-/

@[expose] public section

open Set Filter Topology

namespace MathlibExt.Analysis.ODE.ImplicitRungeKutta.ButcherTableau

variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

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
theorem lipschitz_increment_and_convergence (T : ButcherTableau s) (hA : T.IsExplicit)
    {f : ℝ → E → E} {x₀ X : ℝ} {L : NNReal}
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
