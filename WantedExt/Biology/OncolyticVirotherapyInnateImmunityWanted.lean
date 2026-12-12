/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Equilibria and burst-size thresholds of virotherapy with innate immunity

Let `x, y, v, z ≥ 0` be the nondimensionalized densities of uninfected tumour cells, infected
tumour cells, free oncolytic virus and innate immune cells (time scaled by the infected-cell death
rate, densities by the tumour carrying capacity). With tumour growth rate `r > 0`, infection rate
`a > 0`, burst size `b > 0`, viral clearance rate `e > 0`, immune killing rates `c, d > 0` of
infected cells and virions, immune stimulation rate `m > 0` and immune clearance rate `n > 0`,

`x' = r x (1 - x - y) - a x v`, `y' = a x v - c y z - y`,
`v' = b y - a x v - d v z - e v`, `z' = m y z - n z`

(`field`; the state order is `x, y, v, z`). The set `D = {x, y, v, z ≥ 0, x + y ≤ 1}` is positively
invariant. Write `N = n / m` and `b_{s1} = 1 + e / a`. Stability notions are relative to `D` and
conditional on forward integral curves; the instability clause asserts a finite solution segment in
`D` that leaves a neighbourhood.

Source: T. A. Phan and J. P. Tian, "The role of the innate immune system in oncolytic
virotherapy", Computational and Mathematical Methods in Medicine (2017), Section 2 (system (4),
positive invariance (7), Lemma 2 and equilibria (9)–(12), stability analysis (19)–(44),
Propositions 4–6, Theorems 9 and 14), <https://doi.org/10.1155/2017/6587258>.
-/

@[expose] public section

namespace WantedExt.Biology.OncolyticVirotherapyInnateImmunityWanted

open Filter Set Topology Polynomial

/-- The parameters of the virotherapy model with innate immunity: tumour growth rate `r`, infection
rate `a`, burst size `b`, viral clearance rate `e`, immune killing rates `c, d`, immune
stimulation rate `m` and immune clearance rate `n`.

Source: Phan and Tian (2017), system (4), <https://doi.org/10.1155/2017/6587258>. -/
structure Params where
  /-- The tumour growth rate `r`. -/
  r : ℝ
  /-- The infection rate `a`. -/
  a : ℝ
  /-- The burst size `b`. -/
  b : ℝ
  /-- The viral clearance rate `e`. -/
  e : ℝ
  /-- The immune killing rate `c` of infected cells. -/
  c : ℝ
  /-- The immune killing rate `d` of virions. -/
  d : ℝ
  /-- The immune stimulation rate `m`. -/
  m : ℝ
  /-- The immune clearance rate `n`. -/
  n : ℝ

namespace Params

/-- All parameters are positive.

Source: Phan and Tian (2017), system (4), <https://doi.org/10.1155/2017/6587258>. -/
structure Admissible (P : Params) : Prop where
  r_pos : 0 < P.r
  a_pos : 0 < P.a
  b_pos : 0 < P.b
  e_pos : 0 < P.e
  c_pos : 0 < P.c
  d_pos : 0 < P.d
  m_pos : 0 < P.m
  n_pos : 0 < P.n

/-- The vector field of the system on the state `(x, y, v, z)` (`x 0 = x`, `x 1 = y`, `x 2 = v`,
`x 3 = z`): `x' = r x (1 - x - y) - a x v`, `y' = a x v - c y z - y`,
`v' = b y - a x v - d v z - e v`, `z' = m y z - n z`.

Source: Phan and Tian (2017), system (4), <https://doi.org/10.1155/2017/6587258>. -/
def field (P : Params) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![P.r * x 0 * (1 - x 0 - x 1) - P.a * x 0 * x 2,
    P.a * x 0 * x 2 - P.c * x 1 * x 3 - x 1,
    P.b * x 1 - P.a * x 0 * x 2 - P.d * x 2 * x 3 - P.e * x 2,
    P.m * x 1 * x 3 - P.n * x 3]

/-- The set `D = {x, y, v, z ≥ 0, x + y ≤ 1}`.

Source: Phan and Tian (2017), positive invariance (7), <https://doi.org/10.1155/2017/6587258>. -/
def D : Set (Fin 4 → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ x 0 + x 1 ≤ 1}

/-- The trivial equilibrium `E₀ = (0, 0, 0, 0)`.

Source: Phan and Tian (2017), equilibria (9)–(12), <https://doi.org/10.1155/2017/6587258>. -/
def E0 : Fin 4 → ℝ := ![0, 0, 0, 0]

/-- The tumour-only equilibrium `E₁ = (1, 0, 0, 0)`.

Source: Phan and Tian (2017), equilibria (9)–(12), <https://doi.org/10.1155/2017/6587258>. -/
def E1 : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- The threshold burst size `b_{s1} = 1 + e / a`.

Source: Phan and Tian (2017), Proposition 4, <https://doi.org/10.1155/2017/6587258>. -/
noncomputable def bs1 (P : Params) : ℝ := 1 + P.e / P.a

/-- The relative immune decay rate `N = n / m`.

Source: Phan and Tian (2017), stability analysis, <https://doi.org/10.1155/2017/6587258>. -/
noncomputable def N (P : Params) : ℝ := P.n / P.m

/-- The immune-free equilibrium with virus present,
`E₂ = (e / (a (b - 1)), r e (a b - a - e) / (a (b - 1) (a b - a + r e)),
r (a b - a - e) / (a (a b - a + r e)), 0)`.

Source: Phan and Tian (2017), equilibria (9)–(12), <https://doi.org/10.1155/2017/6587258>. -/
noncomputable def E2 (P : Params) : Fin 4 → ℝ :=
  ![P.e / (P.a * (P.b - 1)),
    P.r * P.e * (P.a * P.b - P.a - P.e) / (P.a * (P.b - 1) * (P.a * P.b - P.a + P.r * P.e)),
    P.r * (P.a * P.b - P.a - P.e) / (P.a * (P.a * P.b - P.a + P.r * P.e)),
    0]

/-- The Jacobian matrix of the field at `x`.

Source: derived here from system (4) of Phan and Tian (2017),
<https://doi.org/10.1155/2017/6587258>; not a statement of the source. -/
noncomputable def jacobian (P : Params) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ P.field x).toLinearMap

/-- The block of the Jacobian at `E₂` in the directions `x, y, v` of the three eigenvalues other
than the immune one.

Source: derived here from system (4) of Phan and Tian (2017),
<https://doi.org/10.1155/2017/6587258>; not a statement of the source. -/
noncomputable def block (P : Params) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => P.jacobian P.E2 i.castSucc j.castSucc

/-- The coefficient `A₁ = -tr` of the characteristic cubic `q(λ) = λ³ + A₁ λ² + A₂ λ + A₃` of the
block at `E₂`.

Source: Phan and Tian (2017), stability analysis (19)–(44), <https://doi.org/10.1155/2017/6587258>
(the coefficients of the cubic as the characteristic polynomial of the block, derived here). -/
noncomputable def A1 (P : Params) : ℝ := -Matrix.trace P.block

/-- The coefficient `A₂` (the sum of the principal `2 × 2` minors) of the characteristic cubic of
the block at `E₂`.

Source: Phan and Tian (2017), stability analysis (19)–(44), <https://doi.org/10.1155/2017/6587258>
(derived here). -/
noncomputable def A2 (P : Params) : ℝ :=
  let M := P.block
  (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
    (M 1 1 * M 2 2 - M 1 2 * M 2 1)

/-- The coefficient `A₃ = -det` of the characteristic cubic of the block at `E₂`.

Source: Phan and Tian (2017), stability analysis (19)–(44), <https://doi.org/10.1155/2017/6587258>
(derived here). -/
noncomputable def A3 (P : Params) : ℝ := -Matrix.det P.block

/-- The Routh–Hurwitz quantity `A₁ A₂ - A₃` of the cubic of the block at `E₂`.

Source: Phan and Tian (2017), stability analysis (19)–(44), <https://doi.org/10.1155/2017/6587258>
(derived here). -/
noncomputable def rh (P : Params) : ℝ := P.A1 * P.A2 - P.A3

/-- An equilibrium `x` is **locally asymptotically stable** relative to `D`: forward integral
curves starting in `D` close enough to `x` stay arbitrarily close to it and converge to it.

Source: derived here from system (4) of Phan and Tian (2017),
<https://doi.org/10.1155/2017/6587258>; not a statement of the source. -/
def IsLocallyAsymptoticallyStable (P : Params) (x : Fin 4 → ℝ) : Prop :=
  (∀ ρ > 0, ∃ s > 0, ∀ y : ℝ → Fin 4 → ℝ,
    IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 ∈ D → dist (y 0) x < s →
      ∀ t, 0 ≤ t → dist (y t) x < ρ) ∧
  ∃ s > 0, ∀ y : ℝ → Fin 4 → ℝ,
    IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 ∈ D → dist (y 0) x < s →
      Tendsto y atTop (𝓝 x)

/-- An equilibrium `x` is **unstable** relative to `D`: there is `ρ > 0` such that arbitrarily
close points of `D` start a solution segment, inside `D`, that reaches distance at least `ρ`
from `x`.

Source: derived here from system (4) of Phan and Tian (2017),
<https://doi.org/10.1155/2017/6587258>; not a statement of the source. -/
def IsUnstable (P : Params) (x : Fin 4 → ℝ) : Prop :=
  ∃ ρ > 0, ∀ s > 0, ∃ x₀ ∈ D, dist x₀ x < s ∧
    ∃ T : ℝ, 0 ≤ T ∧ ∃ y : ℝ → Fin 4 → ℝ, y 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivAt y (P.field (y t)) t) ∧ (∀ t ∈ Icc 0 T, y t ∈ D) ∧
      ρ ≤ dist (y T) x

/-- The numerator polynomial in `v` of the equilibria with active immunity: eliminating `x` and `z`
from the equilibrium equations (`y = N`, `x = 1 - N - a v / r`,
`z = ((b - 1) N - e v) / (c N + d v)`) leaves `F(v) = 0`, the cubic `f` of the source up to the
nonzero factor `-a² d / r` of its leading coefficient.

Source: Phan and Tian (2017), equilibria with active immunity,
<https://doi.org/10.1155/2017/6587258>
(the explicit form of the cubic is derived here). -/
noncomputable def immuneCubic (P : Params) (v : ℝ) : ℝ :=
  P.a * (1 - P.N - P.a * v / P.r) * v * (P.c * P.N + P.d * v) - P.N * (P.c * P.N + P.d * v) -
    P.N * P.c * ((P.b - 1) * P.N - P.e * v)

/-- An **equilibrium with active immune cells** of the system lying in `D`: `z > 0`.

Source: derived here from system (4) of Phan and Tian (2017),
<https://doi.org/10.1155/2017/6587258>; not a statement of the source. -/
def IsImmuneEquilibrium (P : Params) (x : Fin 4 → ℝ) : Prop :=
  x ∈ D ∧ P.field x = 0 ∧ 0 < x 3

end Params

open Params

/-- **Equilibria and burst-size thresholds of virotherapy with innate immunity** (Phan and Tian).
For positive parameters:

0. `D` is forward invariant.
1. `E₀` is unstable, and the Jacobian at `E₀` has the eigenvalues `r, -1, -e, -n` and no other.
2. `E₁` is an equilibrium; it is locally asymptotically stable if `b < b_{s1}` and unstable if
   `b > b_{s1}`.
3. An equilibrium in `D` with `x, y, v > 0` and `z = 0` exists if and only if `b > b_{s1}`, and then
   it is `E₂`; `E₂` equals `E₁` at `b = b_{s1}`.
4. The Jacobian at `E₂` has the eigenvalue `m ȳ - n` (`ȳ` the infected-cell level of `E₂`), the
   characteristic polynomial of its block of the other directions is
   `λ³ + A₁ λ² + A₂ λ + A₃`, with `A₁, A₃ > 0` for `b > b_{s1}`; `E₂` is locally asymptotically
   stable whenever `b > b_{s1}`, `ȳ < N` and `A₁ A₂ - A₃ > 0`; and `A₁ A₂ - A₃ > 0` on an interval
   `(b_{s1}, b_{s2})`. At a burst size `b₀ > b_{s1}` where `A₁ A₂ - A₃` vanishes with nonzero
   derivative in `b`, `A₂ > 0` and `ȳ(b) < N` for `b ∈ (b_{s1}, b₀]`, the block has the pair of
   purely imaginary eigenvalues `± i √A₂` and the negative real eigenvalue `-A₁` (the spectral
   conditions of a Hopf bifurcation of `E₂`: the source's Theorems 9 and 14 assume these
   hypotheses).
5. Every equilibrium with `z > 0` has `y = N`, `x = 1 - N - a v / r` and
   `z = ((b - 1) N - e v) / (c N + d v)`, where `v > 0` is a root of the cubic (`immuneCubic`); the
   cubic has a negative root, so there are at most two equilibria with `z > 0` in `D`; there is a
   critical burst size `b̄` such that they exist only for `b ≤ b̄` and two distinct ones only for
   `b < b̄` (they coalesce at `b = b̄`).

Source: Phan and Tian (2017), Section 2 (system (4), positive invariance (7), Lemma 2 and
equilibria (9)–(12), stability analysis (19)–(44), Propositions 4–6, Theorems 9 and 14),
<https://doi.org/10.1155/2017/6587258>. -/
theorem_wanted virotherapy_equilibria_and_burst_size_thresholds (P : Params)
    (hP : P.Admissible) :
    (∀ y : ℝ → Fin 4 → ℝ, IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 ∈ D →
      ∀ t, 0 ≤ t → y t ∈ D) ∧
    P.IsUnstable E0 ∧
    (∀ c : ℝ, Module.End.HasEigenvalue (fderiv ℝ P.field E0).toLinearMap c ↔
      c = P.r ∨ c = -1 ∨ c = -P.e ∨ c = -P.n) ∧
    P.field E1 = 0 ∧
    (P.b < P.bs1 → P.IsLocallyAsymptoticallyStable E1) ∧
    (P.bs1 < P.b → P.IsUnstable E1) ∧
    ((∃ x ∈ D, P.field x = 0 ∧ 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ x 3 = 0) ↔ P.bs1 < P.b) ∧
    (∀ x ∈ D, P.field x = 0 → 0 < x 0 → 0 < x 1 → 0 < x 2 → x 3 = 0 → x = P.E2) ∧
    ({ P with b := P.bs1 } : Params).E2 = E1 ∧
    (P.bs1 < P.b →
      Module.End.HasEigenvalue (fderiv ℝ P.field P.E2).toLinearMap (P.m * P.E2 1 - P.n) ∧
      P.block.charpoly = X ^ 3 + C P.A1 * X ^ 2 + C P.A2 * X + C P.A3 ∧
      0 < P.A1 ∧ 0 < P.A3 ∧
      (P.E2 1 < P.N → 0 < P.rh → P.IsLocallyAsymptoticallyStable P.E2) ∧
      ∃ b₂ : ℝ, P.bs1 < b₂ ∧ ∀ t ∈ Ioo P.bs1 b₂, 0 < ({ P with b := t } : Params).rh) ∧
    (∀ b₀ : ℝ, P.bs1 < b₀ → ({ P with b := b₀ } : Params).rh = 0 →
      0 < ({ P with b := b₀ } : Params).A2 →
      deriv (fun t => ({ P with b := t } : Params).rh) b₀ ≠ 0 →
      (∀ t ∈ Ioc P.bs1 b₀, ({ P with b := t } : Params).E2 1 < P.N) →
      ({ P with b := b₀ } : Params).block.charpoly =
        (X + C ({ P with b := b₀ } : Params).A1) * (X ^ 2 + C ({ P with b := b₀ } : Params).A2)) ∧
    (∀ x : Fin 4 → ℝ, P.IsImmuneEquilibrium x →
      x 1 = P.N ∧ 0 < x 2 ∧ x 0 = 1 - P.N - P.a * x 2 / P.r ∧
        x 3 = ((P.b - 1) * P.N - P.e * x 2) / (P.c * P.N + P.d * x 2) ∧
        P.immuneCubic (x 2) = 0) ∧
    (∃ v : ℝ, v < 0 ∧ P.immuneCubic v = 0) ∧
    (∀ x x' x'' : Fin 4 → ℝ, P.IsImmuneEquilibrium x → P.IsImmuneEquilibrium x' →
      P.IsImmuneEquilibrium x'' → x = x' ∨ x = x'' ∨ x' = x'') ∧
    ∃ bbar : ℝ, (∀ t : ℝ, (∃ x, ({ P with b := t } : Params).IsImmuneEquilibrium x) → t ≤ bbar) ∧
      ∀ t : ℝ, (∃ x x' : Fin 4 → ℝ, x ≠ x' ∧ ({ P with b := t } : Params).IsImmuneEquilibrium x ∧
        ({ P with b := t } : Params).IsImmuneEquilibrium x') → t < bbar

end WantedExt.Biology.OncolyticVirotherapyInnateImmunityWanted
