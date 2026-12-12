/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.LiminfLimsup

/-!
# Well-posedness and boundary equilibria of a bee–Varroa–virus model

A bee colony infested by *Varroa* mites carries a virus. Healthy bees `B`, infected bees `I`,
virus-free mites `M` and virus-carrying mites `N` form the state `![B, I, M, N]`. The mite
population size depends on the number of bees through a Leslie–Gower competition term, so the
vector field is defined only where the colony is not empty, `B + I ≠ 0`.

The module states the well-posedness and boundedness theorem of the model together with its
boundary equilibria. It proves nothing.
-/

@[expose] public section

namespace WantedExt.Biology.BeeVarroaVirusWanted

open Filter Set

/-- The twelve parameters of the bee–Varroa–virus model, without sign conditions. -/
structure Parameters where
  /-- The queen's daily laying rate `b`; the brood is born healthy or infected in proportion to
  the colony composition. -/
  b : ℝ
  /-- The rate `λ` at which infected mites infect healthy bees. -/
  lam : ℝ
  /-- The rate `γ` of horizontal transmission among adult bees. -/
  γ : ℝ
  /-- The natural bee mortality `m`. -/
  m : ℝ
  /-- The disease-induced mortality `μ` of infected bees. -/
  μ : ℝ
  /-- The birth rate `r` of mites. -/
  r : ℝ
  /-- The natural mortality `n` of mites. -/
  n : ℝ
  /-- The rate `p` of the Leslie–Gower competition among mites. -/
  p : ℝ
  /-- The average number `h` of mites per bee. -/
  h : ℝ
  /-- The rate `β` at which healthy mites acquire the virus from infected bees. -/
  β : ℝ
  /-- The rate `δ` of horizontal transmission from infected to healthy mites. -/
  δ : ℝ
  /-- The rate `e` at which healthy bees remove mites by grooming. -/
  e : ℝ

/-- All twelve parameters are positive. -/
def Parameters.Pos (P : Parameters) : Prop :=
  0 < P.b ∧ 0 < P.lam ∧ 0 < P.γ ∧ 0 < P.m ∧ 0 < P.μ ∧ 0 < P.r ∧
  0 < P.n ∧ 0 < P.p ∧ 0 < P.h ∧ 0 < P.β ∧ 0 < P.δ ∧ 0 < P.e

/-- The domain `𝒟⁰` of the vector field: the states `![B, I, M, N]` with all four
coordinates nonnegative and a nonempty bee colony, `B + I ≠ 0`. -/
def domain : Set (Fin 4 → ℝ) :=
  {X | (∀ i, 0 ≤ X i) ∧ X 0 + X 1 ≠ 0}

/-- The vector field `f = (f_B, f_I, f_M, f_N)` of the model on a state `X = ![B, I, M, N]`:

* `f_B = b B/(B + I) - λ B N - γ B I - m B`,
* `f_I = b I/(B + I) + λ B N + γ B I - (m + μ) I`,
* `f_M = r (M + N) - n M - p/(h (B + I)) M (M + N) - M (β I + δ N + e B)`,
* `f_N = - n N - p/(h (B + I)) N (N + M) + β M I + δ M N - e N B`.

Lean's division by zero is irrelevant on `domain`, where `B + I ≠ 0`. The last factor of `f_M` is
`β I + δ N + e B`, as the Jacobian of the source (Section 3.2) and its equations (12) and (13) for
the curves `ψ` and `η` require; the `f_M` that the source prints has a different sign pattern
there. Locators are those of arXiv:1609.04314. -/
noncomputable def vectorField (P : Parameters) (X : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let B := X 0
  let I := X 1
  let M := X 2
  let N := X 3
  ![P.b * (B / (B + I)) - P.lam * B * N - P.γ * B * I - P.m * B,
    P.b * (I / (B + I)) + P.lam * B * N + P.γ * B * I - (P.m + P.μ) * I,
    P.r * (M + N) - P.n * M - P.p / (P.h * (B + I)) * M * (M + N) -
      M * (P.β * I + P.δ * N + P.e * B),
    -(P.n * N) - P.p / (P.h * (B + I)) * N * (N + M) + P.β * M * I + P.δ * M * N - P.e * N * B]

/-- An equilibrium of the model: a state of `domain` where the vector field vanishes. -/
def IsEquilibrium (P : Parameters) (X : Fin 4 → ℝ) : Prop :=
  X ∈ domain ∧ vectorField P X = 0

/-- The healthy-bee coordinate `μ²-bγ+mμ` over `μγ` of the equilibrium `E₄`. -/
noncomputable def healthyBeesE4 (P : Parameters) : ℝ :=
  (P.μ ^ 2 - P.b * P.γ + P.m * P.μ) / (P.μ * P.γ)

/-- The infected-bee coordinate `bγ-mμ` over `μγ` of the equilibrium `E₄`. -/
noncomputable def infectedBeesE4 (P : Parameters) : ℝ :=
  (P.b * P.γ - P.m * P.μ) / (P.μ * P.γ)

/-- The virus-free-mite coordinate `(r - n - e b/m) h b/(p m)` of the equilibrium `E₃`. -/
noncomputable def mitesE3 (P : Parameters) : ℝ :=
  (P.r - P.n - P.e * P.b / P.m) * P.h * P.b / (P.p * P.m)

/-- The curve `ψ(M, N) = 0` of the source, the equation `f_M = 0` at `B = 0` and
`I = b/(m + μ)`:
`(r - n) M + r N - p (m + μ) M (M + N)/(h b) - β b M/(m + μ) - δ M N`. -/
noncomputable def psiCurve (P : Parameters) (M N : ℝ) : ℝ :=
  (P.r - P.n) * M + P.r * N - P.p * (P.m + P.μ) * M * (M + N) / (P.h * P.b) -
    P.β * P.b * M / (P.m + P.μ) - P.δ * M * N

/-- The curve `η(M, N) = 0` of the source, the equation `f_N = 0` at `B = 0` and
`I = b/(m + μ)`:
`- n N - p (m + μ) N (N + M)/(h b) + β b M/(m + μ) + δ M N`. -/
noncomputable def etaCurve (P : Parameters) (M N : ℝ) : ℝ :=
  -(P.n * N) - P.p * (P.m + P.μ) * N * (N + M) / (P.h * P.b) +
    P.β * P.b * M / (P.m + P.μ) + P.δ * M * N

/-- **Well-posedness, boundedness and boundary equilibria of the bee–Varroa–virus model.**
All twelve parameters are positive.

*Well-posedness and boundedness.* For every initial state `X₀` of `domain` there is a solution
`X` on `[0, ∞)` with `X 0 = X₀` that stays in `domain` at all times `t ≥ 0`, and every solution
on `[0, ∞)` with values in `domain` and the same initial state agrees with it at all times
`t ≥ 0`. A solution on `[0, ∞)` is an integral curve of `vectorField P` on `Set.Ici 0`
(`IsIntegralCurveOn`): at every time `t ≥ 0` its derivative within `[0, ∞)` is `vectorField P`
of its state, which at `t = 0` is the right derivative. The total bee population `B + I` of this
solution is bounded, with `b/(m + μ) ≤ liminf (B + I) ≤ limsup (B + I) ≤ b/m`, and for some
constant `L > 0`, which may depend on the solution, the total mite population satisfies
`M + N ≤ L` at all times `t ≥ 0`.
The `liminf` and `limsup` are those of real functions; the two boundedness statements make them
the genuine limit inferior and superior.

*Boundary equilibria.* `E₁ = (b/m, 0, 0, 0)` and `E₂ = (0, b/(m + μ), 0, 0)` are equilibria. A
state `(B, 0, M, 0)` of healthy bees and virus-free mites with `B, M > 0` is an equilibrium
exactly when `B = b/m` and `M = (r - n - e b/m) h b/(p m)`, the equilibrium `E₃`; its mite
coordinate is positive exactly when `r - n > e b/m`. A state `(B, I, 0, 0)` of bees without mites
and with `B, I > 0` is an equilibrium exactly when
`B = (μ² - bγ + mμ)/(μγ)` and `I = (bγ - mμ)/(μγ)`, the equilibrium `E₄`; both coordinates are
positive exactly when `0 < bγ - mμ < μ²`. A state `(0, I, M, N)` without healthy bees, with
`I > 0` and `M, N ≥ 0`, is an equilibrium exactly when `I = b/(m + μ)` and `(M, N)` lies on both
curves `ψ = 0` and `η = 0` (`psiCurve`, `etaCurve`), so the healthy-bee-free equilibrium `E₅`
arises as an intersection of the two conics in the closed first quadrant of the `(M, N)` plane.

The statement does not assert that the two conics meet outside the origin, and it says nothing
about a coexistence equilibrium (which the source studies numerically) or about stability. The
source does not prove the "exactly when" characterizations of `E₃` and `E₄` stated here, and its
`E₃` differs: it prints `M₃ = (r - e b/m) b h/(r m)`, feasible for `r ≥ e b/m`, and for `E₄` the
condition `0 < bγ - mμ < μ²` as sufficient for feasibility. The formula for `E₃` and its condition
are derived here by setting `I = N = 0` and `B = b/m` in the equation for `M`, which gives the
logistic law `M' = M (r - n - e b/m - p m M/(h b))`. The sign pattern of `f_M` is that of
`vectorField`.

Source: Sara Bernardi and Ezio Venturino, "An epidemiological model of viral infections in a
Varroa-infested bee colony: the case of a bee-dependent mite population size", in Mathematical
Biology and Biological Physics (2017), 165–186, https://doi.org/10.1142/9789813227880_0010,
published version of arXiv:1609.04314 (2016), Section 2 (the model and the theorem on
well-posedness and boundedness) and Section 3 (the equilibria and the healthy-bees-free
equilibrium), https://doi.org/10.48550/arXiv.1609.04314; the locators are those of the arXiv
version. -/
theorem_wanted wellPosed_and_boundaryEquilibria (P : Parameters) (hP : P.Pos) :
    (∀ X₀ ∈ domain, ∃ X : ℝ → Fin 4 → ℝ,
      IsIntegralCurveOn X (fun _ => vectorField P) (Ici 0) ∧ X 0 = X₀ ∧
      (∀ t ∈ Ici (0 : ℝ), X t ∈ domain) ∧
      (∀ Y : ℝ → Fin 4 → ℝ, IsIntegralCurveOn Y (fun _ => vectorField P) (Ici 0) →
        Y 0 = X₀ → (∀ t ∈ Ici (0 : ℝ), Y t ∈ domain) → ∀ t ∈ Ici (0 : ℝ), Y t = X t) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun t => X t 0 + X t 1) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun t => X t 0 + X t 1) ∧
      P.b / (P.m + P.μ) ≤ liminf (fun t => X t 0 + X t 1) atTop ∧
      liminf (fun t => X t 0 + X t 1) atTop ≤ limsup (fun t => X t 0 + X t 1) atTop ∧
      limsup (fun t => X t 0 + X t 1) atTop ≤ P.b / P.m ∧
      ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Ici (0 : ℝ), X t 2 + X t 3 ≤ L) ∧
    IsEquilibrium P ![P.b / P.m, 0, 0, 0] ∧
    IsEquilibrium P ![0, P.b / (P.m + P.μ), 0, 0] ∧
    (∀ B M : ℝ, 0 < B → 0 < M →
      (IsEquilibrium P ![B, 0, M, 0] ↔ B = P.b / P.m ∧ M = mitesE3 P)) ∧
    (0 < mitesE3 P ↔ P.e * P.b / P.m < P.r - P.n) ∧
    (∀ B I : ℝ, 0 < B → 0 < I →
      (IsEquilibrium P ![B, I, 0, 0] ↔ B = healthyBeesE4 P ∧ I = infectedBeesE4 P)) ∧
    ((0 < healthyBeesE4 P ∧ 0 < infectedBeesE4 P) ↔
      (0 < P.b * P.γ - P.m * P.μ ∧ P.b * P.γ - P.m * P.μ < P.μ ^ 2)) ∧
    (∀ I M N : ℝ, 0 < I → 0 ≤ M → 0 ≤ N →
      (IsEquilibrium P ![0, I, M, N] ↔
        I = P.b / (P.m + P.μ) ∧ psiCurve P M N = 0 ∧ etaCurve P M N = 0))

end WantedExt.Biology.BeeVarroaVirusWanted
