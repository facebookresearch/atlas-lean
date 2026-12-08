/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.TuringPatterns
public import MathlibExt.LinearAlgebra.Matrix.MMatrix

/-!
# Nondimensional Turing conditions and the critical diffusion ratio

The linearization of a two-species reaction-diffusion system with Jacobian sign structure
`f_u, f_v > 0`, `g_u, g_v < 0`, rescaled to `u_t = u_xx + u + v`, `v_t = D v_xx - F u - G v`
with `F, G, D > 0`: Turing's conditions `F > G > 1`, `D - G > 2 √(D (F - G))`, the unstable
band of squared wavenumbers, Neumann modes on a finite interval, and the critical diffusion
ratio `D_c = (√(F - G) + √F)²`.
-/

@[expose] public section

namespace WantedExt.Biology.NondimensionalTuringWanted

open Matrix MathlibExt.Biology.Dynamics.TuringPatterns

/-- The Jacobian `J = [[1, 1], [-F, -G]]` of the nondimensionalized kinetics
`(u + v, -F u - G v)` at the homogeneous steady state, with the convention of
`MathlibExt.Biology.Dynamics.TuringPatterns.modeMatrix` (`J i j` is the partial derivative of
the `i`-th reaction term in the `j`-th species). -/
def nondimJacobian (F G : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1; -F, -G]

/-- **Nondimensional Turing conditions and the critical diffusion ratio.** Let `F, G, D > 0`
and `J = [[1, 1], [-F, -G]]`, so that the Fourier mode of wavenumber `k` of
`u_t = u_xx + u + v`, `v_t = D v_xx - F u - G v` evolves under `J - k² diag(1, D)`
(`modeMatrix J 1 D k`); a mode is unstable when this matrix has an eigenvalue with positive
real part (`IsUnstableMode`), and stability without diffusion means `J` is Hurwitz.

1. *Continuous wavenumbers.* `J` is Hurwitz and some real `k` gives an unstable mode iff
   `F > G > 1` and `D - G > 2 √(D (F - G))`.
2. `h(k²) = det (J - k² diag(1, D)) = D k⁴ - (D - G) k² + (F - G)`.
3. Under these conditions the unstable wavenumbers are exactly those with
   `k₋² < k² < k₊²`, `k_±² = (D - G ± √((D - G)² - 4 D (F - G))) / (2 D)`.
4. *Finite domain.* For `L > 0`, `J` is Hurwitz and some Neumann mode `k = n π / L`,
   `n ≥ 1`, of `[0, L]` is unstable iff `F > G > 1`, `D - G > 2 √(D (F - G))` and
   `k₋² < (n π / L)² < k₊²` for some `n ≥ 1`.
5. On every short enough interval no Neumann mode `n ≥ 1` is unstable.
6. Given `F > G > 1`, `D - G > 2 √(D (F - G))` iff `D > D_c = (√(F - G) + √F)²`.
7. Given `F > G > 1` (`F' = F - 1 > G' = G - 1 > 0`) and `D > D_c`, the band is nonempty
   (`k₋² < k₊²`) and every long enough interval has an unstable Neumann mode `n ≥ 1`.

Source: T. E. Woolley, A. L. Krause and E. A. Gaffney, *Bespoke Turing systems*,
Bull. Math. Biol. 83 (2021), 41, Section 2.1, Equations (4)–(19). -/
public theorem_wanted nondimensional_turing_conditions {F G D : ℝ} (hF : 0 < F) (hG : 0 < G)
    (hD : 0 < D) :
    (((nondimJacobian F G).IsHurwitz ∧ ∃ k : ℝ, IsUnstableMode (nondimJacobian F G) 1 D k) ↔
        G < F ∧ 1 < G ∧ 2 * Real.sqrt (D * (F - G)) < D - G) ∧
    (∀ k : ℝ, (modeMatrix (nondimJacobian F G) 1 D k).det =
        D * k ^ 4 - (D - G) * k ^ 2 + (F - G)) ∧
    (G < F → 1 < G → 2 * Real.sqrt (D * (F - G)) < D - G →
      ∀ k : ℝ, IsUnstableMode (nondimJacobian F G) 1 D k ↔
        (D - G - Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D) < k ^ 2 ∧
          k ^ 2 < (D - G + Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D)) ∧
    (∀ L : ℝ, 0 < L →
      (((nondimJacobian F G).IsHurwitz ∧ ∃ n : ℕ, 1 ≤ n ∧
          IsUnstableMode (nondimJacobian F G) 1 D (neumannWavenumber L n)) ↔
        G < F ∧ 1 < G ∧ 2 * Real.sqrt (D * (F - G)) < D - G ∧
          ∃ n : ℕ, 1 ≤ n ∧
            (D - G - Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D) <
              (n * Real.pi / L) ^ 2 ∧
            (n * Real.pi / L) ^ 2 <
              (D - G + Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D))) ∧
    (∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, 0 < L → L ≤ L₀ → ∀ n : ℕ, 1 ≤ n →
      ¬ IsUnstableMode (nondimJacobian F G) 1 D (neumannWavenumber L n)) ∧
    (G < F → 1 < G →
      (2 * Real.sqrt (D * (F - G)) < D - G ↔ (Real.sqrt (F - G) + Real.sqrt F) ^ 2 < D)) ∧
    (G < F → 1 < G → (Real.sqrt (F - G) + Real.sqrt F) ^ 2 < D →
      (D - G - Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D) <
          (D - G + Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D) ∧
        ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∃ n : ℕ, 1 ≤ n ∧
          IsUnstableMode (nondimJacobian F G) 1 D (neumannWavenumber L n))

end WantedExt.Biology.NondimensionalTuringWanted
