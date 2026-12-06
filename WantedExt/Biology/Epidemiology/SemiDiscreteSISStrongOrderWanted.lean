/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Probability.ItoIntegral
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Defs

/-!
# Strong order 1 of the semi-discrete exponential scheme for the stochastic SIS model

In the stochastic SIS model of Gray et al. (population size `K > 0`, contact rate `β > 0`,
recovery rate `γ > 0`, birth rate `b ≥ 0`, noise intensity `σ > 0` on the contact rate), the
number of infectives solves

  `I_t = I_0 + ∫_0^t (η I_s - (β / K) I_s^2) ds + σ ∫_0^t (K - I_s) I_s dW_s`

with `η = β - b - γ` (`sisEta`), where `W` is a standard Wiener process. For `I_0 ∈ (0, K)`
the solution stays in `(0, K)` for all `t ≥ 0` almost surely; the explicit Euler–Maruyama
scheme does not preserve `(0, K)`.

With `V(x) = x / (K - x)`, Itô's formula turns `ẑ_t = V(I_t)` (`transZ`) into the SDE
`dẑ_t = F̂(ẑ_t) dt + σK ẑ_t dW_t` with `F̂(x) = x φ(x)` (`sisFhat`) and
`φ(x) = η - (b + γ) x + σ^2 K^2 x / (1 + x)` (`sisPhi`). The transformed solution has finite
moments `sup_{t ≤ T} E ẑ_t^p < ∞` of every real order `p` (Lemma 1). Freezing `φ` at the left
endpoint of each step of size `Δ ∈ (0, 1)` and solving the resulting linear SDE exactly (the
semi-discrete method) gives the explicit scheme (`schemeX`)

  `X̂_{n+1} = X̂_n exp{(φ(X̂_n) - σ^2 K^2 / 2) Δ + σK ΔW_n}`,
  `X̂_0 = I_0 / (K - I_0)`,

transformed back by `Ŷ_n = K X̂_n / (1 + X̂_n)` (`schemeY`). Since `X̂_n > 0`, the scheme
preserves the domain: `Ŷ_n ∈ (0, K)` for every `n`.

**Theorem (strong order 1).** For every `q > 0` and `T > 0` there is `C`, independent of the
step size `Δ`, such that `E sup_{n = 0, …, ⌈T / Δ⌉} |Ŷ_n - I_{t_n}|^q ≤ C Δ^q`
(`strongOrder_one`, second conclusion). The same declaration also records the transformation
(`strongOrder_one`, first conclusion): `ẑ` satisfies the transformed SDE with the genuine Itô
integral and has uniformly bounded moments of every real order `p`, including negative orders.

Sources: Y. Kiouvrekis and I. S. Stamatiou, "Domain preserving and strongly converging
explicit scheme for the stochastic SIS epidemic model", Journal of Computational and Applied
Mathematics 456 (2025), 116219, https://doi.org/10.1016/j.cam.2024.116219. Preprint:
arXiv:2307.14404 (2023), Introduction and Section 1 (the semi-discrete scheme, Lemma 1) and
Theorem 1, proved in Section 2, https://doi.org/10.48550/arXiv.2307.14404.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

/-- `η = β - b - γ`: the linear growth rate of infectives in the stochastic SIS model with
contact rate `β`, birth rate `b` and recovery rate `γ`. -/
noncomputable def sisEta (β b γ : ℝ) : ℝ := β - b - γ

/-- `φ(x) = η - (b + γ) x + σ^2 K^2 x / (1 + x)`: the frozen coefficient of the
semi-discrete exponential scheme, from the transformed SDE
`dẑ_t = ẑ_t φ(ẑ_t) dt + σK ẑ_t dW_t`. -/
noncomputable def sisPhi (K β b γ σ : ℝ) (x : ℝ) : ℝ :=
  sisEta β b γ - (b + γ) * x + σ ^ 2 * K ^ 2 * x / (1 + x)

/-- `F̂(x) = x * φ(x)`: the drift of the Itô-transformed SDE
`dẑ_t = F̂(ẑ_t) dt + σK ẑ_t dW_t`. -/
noncomputable def sisFhat (K β b γ σ : ℝ) (x : ℝ) : ℝ :=
  x * sisPhi K β b γ σ x

/-- `ẑ_t = V(I_t) = I_t / (K - I_t)`: the Itô-transformed infectives process, where
`V(x) = x / (K - x)`. For `I_t ∈ (0, K)` this is strictly positive. -/
noncomputable def transZ {Ω : Type*} (K : ℝ) (I : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  I t ω / (K - I t ω)

/-- The grid point `t_n = n * Δ` as a nonnegative time. -/
noncomputable def gridPt (Δ : ℝ≥0) (n : ℕ) : ℝ≥0 := (n : ℝ≥0) * Δ

/-- The semi-discrete exponential scheme `X̂` for the transformed variable `ẑ = I / (K - I)`:
`X̂_0 = I_0 / (K - I_0)` and
`X̂_{n+1} = X̂_n exp{(φ(X̂_n) - σ^2 K^2 / 2) Δ + σK (W_{t_{n+1}} - W_{t_n})}`,
driven by the same Wiener process `B` as the SIS equation. -/
noncomputable def schemeX {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (K β b γ σ I₀ : ℝ) (Δ : ℝ≥0) : ℕ → Ω → ℝ
  | 0, _ => I₀ / (K - I₀)
  | n + 1, ω => schemeX B K β b γ σ I₀ Δ n ω * Real.exp
      ((sisPhi K β b γ σ (schemeX B K β b γ σ I₀ Δ n ω) - σ ^ 2 * K ^ 2 / 2) * (Δ : ℝ)
        + σ * K * (B (gridPt Δ (n + 1)) ω - B (gridPt Δ n) ω))

/-- The back-transform `Ŷ_n = K X̂_n / (1 + X̂_n)` approximating the infectives `I_{t_n}`. -/
noncomputable def schemeY {Ω : Type*} (K : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  K * X n ω / (1 + X n ω)

/-- A process `I` solves the stochastic SIS equation of Gray et al. with parameters
`K, β, b, γ, σ` and initial value `I₀`: it is adapted with continuous paths, starts at `I₀`
almost surely, stays in `(0, K)` almost surely, at every time `t` its diffusion integrand
`σ (K - I_u) I_u` is jointly measurable on `(0, t] × Ω` and an `L²(P ⊗ du)`-limit of
elementary predictable integrands (so the stochastic integral below is the genuine Itô
integral), and for every `t ≥ 0`, almost surely,
`I_t = I₀ + ∫_0^t (η I_s - (β / K) I_s^2) ds + ∫_0^t σ (K - I_s) I_s dW_s`
with `η = β - b - γ`, where the stochastic integral is the `L²` Itô integral.
Gray et al. take `K > 0`, `β > 0`, `γ > 0`, `b ≥ 0`, `σ > 0` and `I₀ ∈ (0, K)`; there the
solution exists, is unique and stays in `(0, K)` almost surely. -/
structure IsSISSolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : ℝ≥0 → Ω → ℝ)
    (K β b γ σ I₀ : ℝ) (I : ℝ≥0 → Ω → ℝ) : Prop where
  /-- The solution is adapted to the filtration. -/
  adapted : Adapted F I
  /-- Every path is continuous. -/
  continuous : ∀ ω, Continuous fun t => I t ω
  /-- The solution starts at `I₀` almost surely. -/
  init : ∀ᵐ ω ∂P, I 0 ω = I₀
  /-- The solution stays in `(0, K)` for all times almost surely. -/
  mem_Ioo : ∀ᵐ ω ∂P, ∀ t, I t ω ∈ Set.Ioo 0 K
  /-- The diffusion integrand is Itô-approximable at every time. -/
  ito_approx : ∀ t : ℝ≥0,
    IsItoApproximable P F (fun u ω => σ * (K - I u ω) * I u ω) t
  /-- The SIS integral equation with the `L²` Itô integral. -/
  equation : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, I t ω = I₀
    + ∫ u in (0 : ℝ)..t, (sisEta β b γ * I u.toNNReal ω - β / K * (I u.toNNReal ω) ^ 2)
    + itoIntegral P F B (fun u ω => σ * (K - I u ω) * I u ω) t ω

/-- **Strong order 1 of the semi-discrete exponential scheme** (Kiouvrekis–Stamatiou,
Theorem 1, with the Transformation and Lemma 1 as supporting conclusions). For every
`q > 0` and `T > 0`: first, every solution `I` of the stochastic SIS equation transforms by
`ẑ_t = I_t / (K - I_t)` (`transZ`) into a strictly positive process satisfying the
transformed SDE `ẑ_t = I₀ / (K - I₀) + ∫_0^t F̂(ẑ_s) ds + ∫_0^t σK ẑ_s dW_s` with the genuine
Itô integral (the diffusion integrand is `IsItoApproximable` at every time), and `ẑ` has
uniformly bounded moments of every real order `p` (including negative orders): for each `p`
there is `M` with `ẑ_t^p` integrable and `E ẑ_t^p ≤ M` for all `t ≤ T` (Lemma 1); second,
there is `C`, independent of the step size `Δ`, such that for every `Δ ∈ (0, 1)` and every
solution `I`, `E sup_{n = 0, …, ⌈T / Δ⌉} |Ŷ_n - I_{t_n}|^q ≤ C Δ^q`, where `Ŷ` is the
back-transformed scheme driven by the same Wiener process and `t_n = n Δ`.

Sources: Y. Kiouvrekis and I. S. Stamatiou, "Domain preserving and strongly converging
explicit scheme for the stochastic SIS epidemic model", Journal of Computational and Applied
Mathematics 456 (2025), 116219, https://doi.org/10.1016/j.cam.2024.116219; preprint
arXiv:2307.14404, Theorem 1 (proved in Section 2), https://doi.org/10.48550/arXiv.2307.14404. -/
theorem_wanted strongOrder_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P)
    (hBcont : ∀ ω, Continuous fun t => B t ω)
    (hBF : Adapted F B)
    (hBindep : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) P)
    (K β b γ σ I₀ : ℝ)
    (hK : 0 < K) (hβ : 0 < β) (hγ : 0 < γ) (hb : 0 ≤ b) (hσ : 0 < σ)
    (hI₀ : I₀ ∈ Set.Ioo 0 K)
    (q T : ℝ) (hq : 0 < q) (hT : 0 < T) :
    (∀ I : ℝ≥0 → Ω → ℝ, IsSISSolution P F B K β b γ σ I₀ I →
      (∀ᵐ ω ∂P, ∀ t, 0 < transZ K I t ω) ∧
      (∀ t : ℝ≥0,
        IsItoApproximable P F (fun u ω => σ * K * transZ K I u ω) t) ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P, transZ K I t ω = I₀ / (K - I₀)
        + ∫ u in (0 : ℝ)..t, sisFhat K β b γ σ (transZ K I u.toNNReal ω)
        + itoIntegral P F B (fun u ω => σ * K * transZ K I u ω) t ω) ∧
      (∀ p : ℝ, ∃ M : ℝ, ∀ t : ℝ≥0, (t : ℝ) ≤ T →
        Integrable (fun ω => (transZ K I t ω) ^ p) P ∧
        ∫ ω, (transZ K I t ω) ^ p ∂P ≤ M))
    ∧
    (∃ C : ℝ, ∀ (Δ : ℝ≥0) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (I : ℝ≥0 → Ω → ℝ),
      IsSISSolution P F B K β b γ σ I₀ I →
      ∫ ω, ((Finset.range (⌈T / (Δ : ℝ)⌉₊ + 1)).sup'
        ⟨0, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.zero_le _))⟩
        (fun n => |schemeY K (schemeX B K β b γ σ I₀ Δ) n ω - I (gridPt Δ n) ω| ^ q)) ∂P
        ≤ C * (Δ : ℝ) ^ q)

end WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted
