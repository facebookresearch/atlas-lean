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
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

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

/-- The coefficient `A₁(b) = (r e + a b - a + a b e) / (a (b - 1))` of the cubic factor
`q(λ) = λ³ + A₁ λ² + A₂ λ + A₃` of the characteristic polynomial of the Jacobian at `E₂`.

Source: Phan and Tian (2017), equation (39) (called `a₁` there), <https://doi.org/10.1155/2017/6587258>. -/
noncomputable def A1 (P : Params) : ℝ :=
  (P.r * P.e + P.a * P.b - P.a + P.a * P.b * P.e) / (P.a * (P.b - 1))

/-- The coefficient `A₂(b) = r e (b e + b - 1) / (a (b - 1)²) +
r e (a b - a - e) (r - a) / (a (b - 1) (a b - a + r e))` of the cubic factor `q`.

Source: Phan and Tian (2017), equations (39) and (49) (called `a₂` there), <https://doi.org/10.1155/2017/6587258>. -/
noncomputable def A2 (P : Params) : ℝ :=
  P.r * P.e * (P.b * P.e + P.b - 1) / (P.a * (P.b - 1) ^ 2) +
    P.r * P.e * (P.a * P.b - P.a - P.e) * (P.r - P.a) /
      (P.a * (P.b - 1) * (P.a * P.b - P.a + P.r * P.e))

/-- The coefficient `A₃(b) = r e (a b - a - e) / (a (b - 1))` of the cubic factor `q`.

Source: Phan and Tian (2017), equation (39) (called `a₃` there), <https://doi.org/10.1155/2017/6587258>. -/
noncomputable def A3 (P : Params) : ℝ :=
  P.r * P.e * (P.a * P.b - P.a - P.e) / (P.a * (P.b - 1))

/-- The cubic `q(λ) = λ³ + A₁ λ² + A₂ λ + A₃`.

Source: Phan and Tian (2017), equation (38), <https://doi.org/10.1155/2017/6587258>. -/
noncomputable def qpoly (P : Params) : ℝ[X] := X ^ 3 + C P.A1 * X ^ 2 + C P.A2 * X + C P.A3

/-- The Routh–Hurwitz quantity `H(b) = A₁ A₂ - A₃` of the cubic `q`.

Source: Phan and Tian (2017), inequality (41), <https://doi.org/10.1155/2017/6587258>. -/
noncomputable def rh (P : Params) : ℝ := P.A1 * P.A2 - P.A3

/-- The coefficient `a₂ = (c / d) N + (r / a) (N - 1)` of the cubic `f` for the equilibria with
active immunity.

Source: Phan and Tian (2017), equation (12), <https://doi.org/10.1155/2017/6587258>. -/
noncomputable def ca2 (P : Params) : ℝ := P.c / P.d * P.N + P.r / P.a * (P.N - 1)

/-- The coefficient `a₁ = (r N / a²) ((c / d) (-a + a N - e) + 1)` of the cubic `f`.

Source: Phan and Tian (2017), equation (12), <https://doi.org/10.1155/2017/6587258>. -/
noncomputable def ca1 (P : Params) : ℝ :=
  P.r * P.N / P.a ^ 2 * (P.c / P.d * (-P.a + P.a * P.N - P.e) + 1)

/-- The coefficient `a₀ = b (r N² / a²) (c / d)` of the cubic `f` (it depends on the burst size).

Source: Phan and Tian (2017), equation (12), <https://doi.org/10.1155/2017/6587258>. -/
noncomputable def ca0 (P : Params) : ℝ := P.b * (P.r * P.N ^ 2 / P.a ^ 2) * (P.c / P.d)

/-- The cubic `f(v) = v³ + a₂ v² + a₁ v + a₀`, whose positive roots `v` give the equilibria with
active immunity.

Source: Phan and Tian (2017), equation (12), <https://doi.org/10.1155/2017/6587258>. -/
noncomputable def cubic (P : Params) (v : ℝ) : ℝ := v ^ 3 + P.ca2 * v ^ 2 + P.ca1 * v + P.ca0

/-- The larger critical point `A = (-a₂ + √(a₂² - 3 a₁)) / 3` of `f`.

Source: Phan and Tian (2017), proof of Proposition 8 (called `v₂*`), <https://doi.org/10.1155/2017/6587258>. -/
noncomputable def vstar (P : Params) : ℝ :=
  (-P.ca2 + Real.sqrt (P.ca2 ^ 2 - 3 * P.ca1)) / 3

/-- The critical burst size
`b̄ = (a² d / (r c N²)) (-2 a₂³ + 9 a₁ a₂ + 2 (a₂² - 3 a₁)^{3/2}) / 27`, at which `f` has the
repeated root `A`.

Source: Phan and Tian (2017), equation (47), <https://doi.org/10.1155/2017/6587258>. -/
noncomputable def bbar (P : Params) : ℝ :=
  P.a ^ 2 * P.d / (P.r * P.c * P.N ^ 2) *
    (-2 * P.ca2 ^ 3 + 9 * P.ca1 * P.ca2 +
      2 * ((P.ca2 ^ 2 - 3 * P.ca1) * Real.sqrt (P.ca2 ^ 2 - 3 * P.ca1))) / 27

/-- The bound `u* = min {(1 - N) r / a, ((b - 1) / e) N}` on `v` for `x > 0` and `z > 0`.

Source: Phan and Tian (2017), equilibria with active immunity (after (13)), <https://doi.org/10.1155/2017/6587258>. -/
noncomputable def ustar (P : Params) : ℝ :=
  min ((1 - P.N) * (P.r / P.a)) ((P.b - 1) / P.e * P.N)

/-- An **equilibrium with active immune cells** of the system lying in `D`: `z > 0`.

Source: derived here from system (4) of Phan and Tian (2017), <https://doi.org/10.1155/2017/6587258>; not a statement of the
source. -/
def IsImmuneEquilibrium (P : Params) (x : Fin 4 → ℝ) : Prop :=
  x ∈ D ∧ P.field x = 0 ∧ 0 < x 3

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

end Params

open Params

/-- **Equilibria and burst-size thresholds of virotherapy with innate immunity** (Phan and Tian).
For positive parameters:

0. `D` is forward invariant; `E₀` and `E₁` are equilibria.
1. `E₀` is unstable, and the Jacobian at `E₀` has the eigenvalues `r, -1, -e, -n` and no other.
2. `E₁` is locally asymptotically stable if `b < b_{s1}` and unstable if `b > b_{s1}`.
3. An equilibrium in `D` with `x, y, v > 0` and `z = 0` exists if and only if `b > b_{s1}`, and then
   it is `E₂`; `E₂` equals `E₁` at `b = b_{s1}`. The equilibria in `D` are exactly `E₀`, `E₁`, `E₂`
   (for `b > b_{s1}`) and the equilibria with `z > 0`.
4. For `b > b_{s1}` the characteristic polynomial of the Jacobian at `E₂` is
   `(λ - (m ȳ - n)) q(λ)` with `q(λ) = λ³ + A₁ λ² + A₂ λ + A₃` (`A₁, A₃ > 0`); `E₂` is locally
   asymptotically stable whenever `ȳ < N` and `A₁ A₂ - A₃ > 0` (Proposition 6). `A₁ A₂ - A₃` has a
   root `b₀ > b_{s1}` with negative derivative (Property 7), and a smallest root `b_{s2} > b_{s1}`
   with `A₁ A₂ - A₃ > 0` on `(b_{s1}, b_{s2})`.
5. (Hopf eigenvalue branch, Theorem 9 of the source.) If `b₀ > b_{s1}`, `A₁ A₂ - A₃` vanishes at
   `b₀` with negative derivative and `ȳ(b) < N` for `b ∈ (b_{s1}, b₀]`, then at `b₀` the Jacobian
   at `E₂` has the eigenvalue `m ȳ - n < 0`, the real eigenvalue `-A₁ < 0` and the pair `± i √A₂`
   with `A₂ > 0`; and in a neighbourhood of `b₀` (inside `ȳ < N`) the cubic `q` has a complex
   root `α(b) + i β(b)` with `β > 0`, `α(b₀) = 0`, `α'(b₀) ≠ 0`, `α < 0` below and `α > 0` above
   `b₀`. This is the spectral Hopf condition; the existence of periodic solutions, which the source
   states in Theorems 13 and 14 for every `b` in a two-sided neighbourhood (more than a Hopf
   bifurcation gives, which yields periodic solutions on one side of `b₀` only), is not stated.
6. (Equilibria with active immunity.) Every equilibrium with `z > 0` has `y = N`,
   `x = 1 - N - a v / r` and `z = ((b - 1) N - e v) / (c N + d v)` with `v > 0` a root of the cubic
   `f` (Equation (12)); `a₀ > 0` and `f` has a negative root, so there are at most two such
   equilibria; if `a₁, a₂ > 0` there are none. They exist only if `a₂² > 3 a₁`, `A > 0` and
   `b ≤ b̄` (Equation (47)); two distinct ones exist only for `b < b̄`; and when `a₂² > 3 a₁`,
   `A > 0` and `b = b̄`, the cubic has the repeated root `A`, and if also `A < u*` there is
   exactly one such equilibrium (the merger of the two). Here `u* = min {(1 - N) r / a,
   ((b - 1) / e) N}` is needed because the larger root can leave `D` before the merger; the page
   states the merger without it.

Source: Phan and Tian (2017), Section 2 (system (4), positive invariance (7), Lemma 2 and
equilibria (9)–(12), stability analysis (19)–(44), Propositions 4–6 and 8, Property 7, Lemma 10,
Lemma 11, Theorems 9 and 14), <https://doi.org/10.1155/2017/6587258>. -/
theorem_wanted virotherapy_equilibria_and_burst_size_thresholds (P : Params)
    (hP : P.Admissible) :
    (∀ y : ℝ → Fin 4 → ℝ, IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 ∈ D →
      ∀ t, 0 ≤ t → y t ∈ D) ∧
    P.field E0 = 0 ∧ P.field E1 = 0 ∧
    P.IsUnstable E0 ∧
    (∀ c : ℝ, Module.End.HasEigenvalue (fderiv ℝ P.field E0).toLinearMap c ↔
      c = P.r ∨ c = -1 ∨ c = -P.e ∨ c = -P.n) ∧
    (P.b < P.bs1 → P.IsLocallyAsymptoticallyStable E1) ∧
    (P.bs1 < P.b → P.IsUnstable E1) ∧
    ((∃ x ∈ D, P.field x = 0 ∧ 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ x 3 = 0) ↔ P.bs1 < P.b) ∧
    (∀ x ∈ D, P.field x = 0 → 0 < x 0 → 0 < x 1 → 0 < x 2 → x 3 = 0 → x = P.E2) ∧
    ({ P with b := P.bs1 } : Params).E2 = E1 ∧
    (∀ x ∈ D, P.field x = 0 ↔
      x = E0 ∨ x = E1 ∨ (P.bs1 < P.b ∧ x = P.E2) ∨ P.IsImmuneEquilibrium x) ∧
    (P.bs1 < P.b →
      (P.jacobian P.E2).charpoly = (X - C (P.m * P.E2 1 - P.n)) * P.qpoly ∧
      0 < P.A1 ∧ 0 < P.A3 ∧
      (P.E2 1 < P.N → 0 < P.rh → P.IsLocallyAsymptoticallyStable P.E2)) ∧
    (∃ b₀ : ℝ, P.bs1 < b₀ ∧ ({ P with b := b₀ } : Params).rh = 0 ∧
      deriv (fun t => ({ P with b := t } : Params).rh) b₀ < 0) ∧
    (∃ b₂ : ℝ, P.bs1 < b₂ ∧ ({ P with b := b₂ } : Params).rh = 0 ∧
      ∀ t ∈ Ioo P.bs1 b₂, 0 < ({ P with b := t } : Params).rh) ∧
    (∀ b₀ : ℝ, P.bs1 < b₀ → ({ P with b := b₀ } : Params).rh = 0 →
      deriv (fun t => ({ P with b := t } : Params).rh) b₀ < 0 →
      (∀ t ∈ Ioc P.bs1 b₀, ({ P with b := t } : Params).E2 1 < P.N) →
      0 < ({ P with b := b₀ } : Params).A2 ∧
      ({ P with b := b₀ } : Params).E2 1 * P.m - P.n < 0 ∧
      (({ P with b := b₀ } : Params).jacobian ({ P with b := b₀ } : Params).E2).charpoly =
        (X - C (P.m * ({ P with b := b₀ } : Params).E2 1 - P.n)) *
          ((X + C ({ P with b := b₀ } : Params).A1) *
            (X ^ 2 + C ({ P with b := b₀ } : Params).A2)) ∧
      ∃ δ > 0, ∃ α β : ℝ → ℝ,
        (∀ t ∈ Ioo (b₀ - δ) (b₀ + δ), P.bs1 < t ∧ ({ P with b := t } : Params).E2 1 < P.N ∧
          0 < β t ∧ Polynomial.aeval (⟨α t, β t⟩ : ℂ) ({ P with b := t } : Params).qpoly = 0) ∧
        α b₀ = 0 ∧ DifferentiableAt ℝ α b₀ ∧ deriv α b₀ ≠ 0 ∧
        (∀ t ∈ Ioo (b₀ - δ) b₀, α t < 0) ∧ ∀ t ∈ Ioo b₀ (b₀ + δ), 0 < α t) ∧
    (∀ x : Fin 4 → ℝ, P.IsImmuneEquilibrium x →
      x 1 = P.N ∧ 0 < x 2 ∧ x 0 = 1 - P.N - P.a * x 2 / P.r ∧
        x 3 = ((P.b - 1) * P.N - P.e * x 2) / (P.c * P.N + P.d * x 2) ∧ P.cubic (x 2) = 0) ∧
    0 < P.ca0 ∧ (∃ v : ℝ, v < 0 ∧ P.cubic v = 0) ∧
    (∀ x x' x'' : Fin 4 → ℝ, P.IsImmuneEquilibrium x → P.IsImmuneEquilibrium x' →
      P.IsImmuneEquilibrium x'' → x = x' ∨ x = x'' ∨ x' = x'') ∧
    (0 < P.ca1 → 0 < P.ca2 → ∀ x : Fin 4 → ℝ, ¬ P.IsImmuneEquilibrium x) ∧
    ((∃ x : Fin 4 → ℝ, P.IsImmuneEquilibrium x) →
      0 < P.ca2 ^ 2 - 3 * P.ca1 ∧ 0 < P.vstar ∧ P.b ≤ P.bbar) ∧
    ((∃ x x' : Fin 4 → ℝ, x ≠ x' ∧ P.IsImmuneEquilibrium x ∧ P.IsImmuneEquilibrium x') →
      P.b < P.bbar) ∧
    (0 < P.ca2 ^ 2 - 3 * P.ca1 → 0 < P.vstar → P.b = P.bbar →
      P.cubic P.vstar = 0 ∧ 3 * P.vstar ^ 2 + 2 * P.ca2 * P.vstar + P.ca1 = 0 ∧
      (P.vstar < P.ustar →
        ∀ x : Fin 4 → ℝ, P.IsImmuneEquilibrium x ↔
          x = ![1 - P.N - P.a * P.vstar / P.r, P.N, P.vstar,
            ((P.b - 1) * P.N - P.e * P.vstar) / (P.c * P.N + P.d * P.vstar)]))

end WantedExt.Biology.OncolyticVirotherapyInnateImmunityWanted
