/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.EpidemicPopulationGamePBR.Model
public import MathlibExt.GameTheory.EvolutionaryDynamicsModel
public import Mathlib.Order.Fin.Basic
import Mathlib.Tactic

/-!
# The SIRS epidemic population game with a dynamic payoff mechanism: model

A population chooses among `n` strategies with transmission levels `β i` and intrinsic costs
`c i`. Its state `x` lies in the probability simplex and evolves by the mean dynamic of a revision
protocol `T` driven by the payoff `p = r - c`, while the infectious and recovered fractions `I`, `R`
follow a normalized SIRS model with transmission rate `𝓑 = β ⬝ᵥ x`. A planner sets the reward
`r = q β + r*` through an internal state `q` with `q̇ = G(I, R, 𝓑)`. Given a cost budget `c*`, the
optimal endemic transmission rate `β*` is the least `β ⬝ᵥ y` over the states `y` of the simplex
with `c̃ ⬝ᵥ y ≤ c*`, where `c̃ i = c i - c ⊤`.

## Main definitions

* `Data`, `Data.IsAdmissible`: the data of the game and the conditions on it.
* `Data.IsOptimal`, `Data.xstar`, `Data.betaStar`, `Data.Istar`, `Data.Rstar`: the optimal
  endemic transmission rate, its minimizer and the optimal endemic state.
* `Data.IsCaseII`, `Data.qUpper`, `Data.qLower`, `Data.Qstar`, `Data.rstar`, `Data.payoff`: the
  two cases of the budget, the equilibrium set `𝔔*` of the planner's state, the stationary reward
  and the payoff.
* `Data.lyapunov`, `Data.equilibriumSet`: the Lyapunov function `L` and the set `𝔼*`.
* `IsSolution`: a solution of the closed loop on `[0, ∞)`.
* `Data.IsAttractingZeroSet`: global asymptotic stability in the sense of the source's
  Definition 6.

## Main results

* `Data.exists_unique_isOptimal`: the optimal endemic transmission rate has a unique minimizer.
* `Data.mem_bestResponses_payoff_iff`: the best responses `y` to the payoff at `q` with
  `β ⬝ᵥ y = β*` are `x*`, and only for `q ∈ 𝔔*`.
* `Data.lyapunov_eq_zero_iff`: `𝔼*` is the zero set of `L`.

## Implementation notes

The rates `σ`, `γ`, `ω` are primitive. The epidemic part of the Lyapunov function is the storage
function `Parameters.epgStorage` of `Domains.Biology.Epidemiology.EpidemicPopulationGamePBR`, for
the parameters `Data.toParameters` (`κ = 1`, `β̄ = β*`, `r̄ = r*` and constant costs).

## References

* N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary dynamics*,
  Automatica 153 (2023), 111016; arXiv:2201.10529, Sections 1 and 3.
-/

@[expose] public section

open Set Filter Real Finset
open scoped Topology

namespace Domains.Biology.Epidemiology.EpidemicPopulationGameEDM

open MathlibExt.GameTheory.EvolutionaryDynamicsModel
open Domains.Biology.Epidemiology.EpidemicPopulationGamePBR (Parameters)

variable {n : ℕ}

/-- **Data of the SIRS epidemic population game with a dynamic payoff mechanism.** For `n`
strategies: the transmission levels `β i` and intrinsic costs `c i` of the strategies, the
removal, recovery and immunity-loss rates `σ`, `γ` and `ω` of the SIRS model, the design
parameters `υ` and `ρ*` of the payoff mechanism, and the cost budget `c*`. The conditions on them
are collected in `Data.IsAdmissible`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Sections 1.1 and 1.2 (`β`, `c`, `σ`,
`γ`, `ω`), Definition 2 (`c*`) and Definition 4 (the design parameters `υ`, `ρ*` and `c*`). -/
structure Data (n : ℕ) where
  /-- The transmission levels `β i` of the strategies. -/
  β : Fin n → ℝ
  /-- The intrinsic costs `c i` of the strategies. -/
  c : Fin n → ℝ
  /-- The removal rate `σ`. -/
  σ : ℝ
  /-- The recovery rate `γ`. -/
  γ : ℝ
  /-- The immunity-loss rate `ω`. -/
  ω : ℝ
  /-- The design parameter `υ` of the planner's dynamics. -/
  υ : ℝ
  /-- The design parameter `ρ*` of the stationary reward. -/
  ρ : ℝ
  /-- The cost budget `c*`. -/
  cstar : ℝ

namespace Data

variable [NeZero n] (D : Data n)

/-- **Cost differentials.** For the data of the game, `c̃ i = c i - c ⊤`, the cost of strategy `i`
relative to the last strategy `⊤`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 1.2 (`c̃ᵢ = cᵢ - cₙ`). -/
def ctilde : Fin n → ℝ := fun i => D.c i - D.c ⊤

/-- **The constant `η` of the SIRS model.** For the data of the game, `η = ω / (ω + γ)`, with
Lean's convention `x / 0 = 0`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 1.2 (`η := ω / (ω + γ)`, with
the endemic equilibrium `(I*, R*)`). -/
noncomputable def η : ℝ := D.ω / (D.ω + D.γ)

/-- **States attaining the optimal endemic transmission rate.** A vector `x` in the simplex with
`c̃ ⬝ᵥ x ≤ c*` such that `β ⬝ᵥ x ≤ β ⬝ᵥ y` for every `y` in the simplex with `c̃ ⬝ᵥ y ≤ c*`: a
minimizer of the transmission rate `β ⬝ᵥ y` within the cost budget.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Definition 2 (the problem (5)) and
Remark 3 (its minimizer (7)). -/
def IsOptimal (x : Fin n → ℝ) : Prop :=
  x ∈ simplex (Fin n) ∧ D.ctilde ⬝ᵥ x ≤ D.cstar ∧
    ∀ y ∈ simplex (Fin n), D.ctilde ⬝ᵥ y ≤ D.cstar → D.β ⬝ᵥ x ≤ D.β ⬝ᵥ y

open Classical in
/-- **The optimal population state.** A state attaining the optimal endemic transmission rate
(`Data.IsOptimal`), chosen when one exists, and `0` otherwise.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Remark 3 (the minimizer `x*` of (7)).
The value `0` when no minimizer exists is a convention not stated in the cited source. -/
noncomputable def xstar : Fin n → ℝ :=
  if h : ∃ x, D.IsOptimal x then h.choose else 0

/-- **Optimal endemic transmission rate.** For the data of the game, `β* = β ⬝ᵥ x*`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Definition 2 (`β*` as the value of the
problem (5)) and Remark 3 (`β* = β ⬝ᵥ x*`). -/
noncomputable def betaStar : ℝ := D.β ⬝ᵥ D.xstar

/-- **Optimal endemic infectious fraction.** For the data of the game, `I* = η (1 - σ / β*)`, with
Lean's convention `x / 0 = 0`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 1.2 (`I* := η (1 - σ / β*)`). -/
noncomputable def Istar : ℝ := D.η * (1 - D.σ / D.betaStar)

/-- **Optimal endemic recovered fraction.** For the data of the game, `R* = (1 - η) (1 - σ / β*)`,
with Lean's convention `x / 0 = 0`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 1.2
(`R* := (1 - η) (1 - σ / β*)`). -/
noncomputable def Rstar : ℝ := (1 - D.η) * (1 - D.σ / D.betaStar)

open Classical in
/-- **Stationary reward.** For the data of the game, `r* i = c̃ i - ρ*` if `x* i = 0`, and
`r* i = c̃ i` otherwise.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 3.2 (the stationary reward
vector `r*` after (9b)). -/
noncomputable def rstar : Fin n → ℝ := fun i =>
  if D.xstar i = 0 then D.ctilde i - D.ρ else D.ctilde i

/-- **Payoff of the mechanism.** For the data of the game and a planner state `q`, the payoff
`p = q β + r* - c`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 1.1 (the payoff `p = r - c` of
(1)) and Section 3.2 (the reward `r = H = q β + r*` of (9b)). -/
noncomputable def payoff (q : ℝ) : Fin n → ℝ := q • D.β + D.rstar - D.c

/-- **Case II of the budget.** The budget `c*` equals some cost differential `c̃ i`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Definition 3, where Case II asks
`c* = c̃_{i*}` for a positive `i* ≤ n - 1` and `n ≥ 3`. -/
def IsCaseII : Prop := ∃ i, D.cstar = D.ctilde i

open Classical in
/-- **Upper end of the equilibrium set of the planner's state.** `ζ₁* = ρ* / (β ⊤ - β*)` in
Case II (`Data.IsCaseII`) and `0` otherwise, with Lean's convention `x / 0 = 0`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Theorem 1 (`ζ₁* := ρ* (βₙ - β*)⁻¹`, and
`𝔔* = {0}` in Case I). -/
noncomputable def qUpper : ℝ := if D.IsCaseII then D.ρ / (D.β ⊤ - D.betaStar) else 0

open Classical in
/-- **Lower end of the equilibrium set of the planner's state, negated.** `ζ₂* = ρ* / (β* - β 0)`
in Case II (`Data.IsCaseII`) and `0` otherwise, with Lean's convention `x / 0 = 0`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Theorem 1 (`ζ₂* := ρ* (β* - β₁)⁻¹`, and
`𝔔* = {0}` in Case I). -/
noncomputable def qLower : ℝ := if D.IsCaseII then D.ρ / (D.betaStar - D.β 0) else 0

/-- **Equilibrium set of the planner's state.** `𝔔* = [-ζ₂*, ζ₁*]`, with `ζ₁* = Data.qUpper` and
`ζ₂* = Data.qLower`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Theorem 1 (`𝔔* = {0}` in Case I and
`[-ζ₂*, ζ₁*]` in Case II). -/
noncomputable def Qstar : Set ℝ := Icc (-D.qLower) D.qUpper

/-- **The mechanism as parameters of the perturbed best response model.** The parameters of
`Domains.Biology.Epidemiology.EpidemicPopulationGamePBR` with the transmission levels `β`, the
recovery rate `γ`, `θ = σ - γ`, `ψ = ω - σ + γ`, `κ = 1`, the constant `υ`, the target
`β̄ = β*`, the stationary reward `r̄ = r*` and the constant costs `c`. They serve to reuse that
model's epidemic storage function.

Source: derived here (an encoding of the model of N. C. Martins, J. Certório and R. J. La,
*Epidemic population games and evolutionary dynamics*, Automatica 153 (2023), 111016;
arXiv:2201.10529, Section 3.2, (9a)–(9b), into these parameters). -/
noncomputable def toParameters : Parameters n where
  β := D.β
  γ := D.γ
  ψ := D.ω - D.σ + D.γ
  θ := D.σ - D.γ
  κ := 1
  υ := D.υ
  βbar := D.betaStar
  rbar := D.rstar
  c := fun _ => D.c

end Data

/-- **Standing conditions on the data of the game.** The transmission levels are strictly
increasing (`β 0 < ⋯ < β ⊤`), the intrinsic costs strictly decreasing (`c 0 > ⋯ > c ⊤`), the
convexity condition `(c j - c k) / (β k - β j) < (c i - c j) / (β j - β i)` holds for every three
consecutive strategies `i, j, k`, the budget satisfies `0 < c* < c̃ 0`, and `ρ* > 0`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 1.2 (the orderings), Definition
2 (the range of `c*`), Assumption 1 (the convexity condition (6)) and Definition 4 (`ρ* > 0`). -/
structure Data.IsAdmissible [NeZero n] (D : Data n) : Prop where
  /-- The transmission levels are strictly increasing. -/
  strictMono_β : StrictMono D.β
  /-- The intrinsic costs are strictly decreasing. -/
  strictAnti_c : StrictAnti D.c
  /-- The convexity condition for consecutive strategies. -/
  convex : ∀ i j k : Fin n, j.val = i.val + 1 → k.val = j.val + 1 →
    (D.c j - D.c k) / (D.β k - D.β j) < (D.c i - D.c j) / (D.β j - D.β i)
  /-- The budget is positive. -/
  cstar_pos : 0 < D.cstar
  /-- The budget is below the largest cost differential. -/
  cstar_lt : D.cstar < D.ctilde 0
  /-- `ρ*` is positive. -/
  ρ_pos : 0 < D.ρ

/-! ### The optimal endemic transmission rate -/

-- A chain of decreases: if `g (m + 1) < g m` for `a ≤ m < b`, then `g b < g a`.
private theorem chain_lt {g : ℕ → ℝ} {a b : ℕ} (hab : a < b)
    (h : ∀ m, a ≤ m → m < b → g (m + 1) < g m) : g b < g a := by
  induction b, hab using Nat.le_induction with
  | base => exact h a le_rfl (Nat.lt_succ_self a)
  | succ b hb ih =>
    exact (h b (by omega) (Nat.lt_succ_self b)).trans
      (ih fun m h1 h2 => h m h1 (by omega))

namespace Data

variable [NeZero n] (D : Data n)

-- The supporting-line argument: if `β k + λ c̃ k ≥ g₀` for every `k`, with equality exactly on
-- `Sp`, and `x̂` is the only state supported on `Sp` with `c̃ ⬝ᵥ x̂ = c*`, then `x̂` is the unique
-- state attaining the optimal endemic transmission rate.
private theorem isOptimal_unique {lam g₀ : ℝ} {Sp : Fin n → Prop} {xh : Fin n → ℝ}
    (hlam : 0 < lam) (hg : ∀ k, g₀ ≤ D.β k + lam * D.ctilde k)
    (hgeq : ∀ k, D.β k + lam * D.ctilde k = g₀ → Sp k)
    (hgeq' : ∀ k, Sp k → D.β k + lam * D.ctilde k = g₀)
    (hxh : xh ∈ simplex (Fin n)) (hxhc : D.ctilde ⬝ᵥ xh = D.cstar)
    (hxhSp : ∀ k, ¬ Sp k → xh k = 0)
    (huniq : ∀ x ∈ simplex (Fin n), (∀ k, ¬ Sp k → x k = 0) → D.ctilde ⬝ᵥ x = D.cstar → x = xh) :
    D.IsOptimal xh ∧ ∀ x, D.IsOptimal x → x = xh := by
  -- the lower bound `β ⬝ᵥ y ≥ g₀ - λ c̃ ⬝ᵥ y` on the simplex
  have hlow : ∀ y ∈ simplex (Fin n), g₀ - lam * (D.ctilde ⬝ᵥ y) ≤ D.β ⬝ᵥ y := by
    intro y hy
    have : ∑ k, y k * (g₀ - lam * D.ctilde k) ≤ ∑ k, y k * D.β k :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (by linarith [hg k]) (hy.1 k)
    have e1 : ∑ k, y k * (g₀ - lam * D.ctilde k) = g₀ - lam * (D.ctilde ⬝ᵥ y) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy.2, one_mul, dotProduct]
      rw [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∑ k, y k * D.β k = D.β ⬝ᵥ y := by
      simp only [dotProduct]; exact Finset.sum_congr rfl fun k _ => by ring
    linarith
  -- the value at `x̂`
  have hval : D.β ⬝ᵥ xh = g₀ - lam * D.cstar := by
    have : ∀ k, xh k * D.β k = xh k * (g₀ - lam * D.ctilde k) := by
      intro k
      by_cases hk : Sp k
      · rw [← hgeq' k hk]; ring
      · rw [hxhSp k hk]; ring
    have e1 : D.β ⬝ᵥ xh = ∑ k, xh k * (g₀ - lam * D.ctilde k) := by
      simp only [dotProduct, ← this]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1, ← hxhc]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hxh.2, one_mul, dotProduct]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hopt : D.IsOptimal xh := by
    refine ⟨hxh, hxhc.le, fun y hy hyc => ?_⟩
    have := hlow y hy
    have : lam * (D.ctilde ⬝ᵥ y) ≤ lam * D.cstar := mul_le_mul_of_nonneg_left hyc hlam.le
    linarith
  refine ⟨hopt, fun x hx => ?_⟩
  have hle : D.β ⬝ᵥ x ≤ D.β ⬝ᵥ xh := hx.2.2 xh hxh hxhc.le
  have hlx := hlow x hx.1
  -- `∑ x k (β k + λ c̃ k - g₀) = λ (c̃ ⬝ᵥ x - c*) ≤ 0`, with nonnegative terms
  have hsum : ∑ k, x k * (D.β k + lam * D.ctilde k - g₀) =
      D.β ⬝ᵥ x + lam * (D.ctilde ⬝ᵥ x) - g₀ := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      hx.1.2, one_mul, dotProduct]
    rw [Finset.mul_sum]
    congr 1
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · exact Finset.sum_congr rfl fun k _ => by ring
  have hterm : ∀ k, 0 ≤ x k * (D.β k + lam * D.ctilde k - g₀) := fun k =>
    mul_nonneg (hx.1.1 k) (by linarith [hg k])
  have hc : D.ctilde ⬝ᵥ x = D.cstar := by
    by_contra hne
    have hlt : D.ctilde ⬝ᵥ x < D.cstar := lt_of_le_of_ne hx.2.1 hne
    have h1 : 0 ≤ ∑ k, x k * (D.β k + lam * D.ctilde k - g₀) := Finset.sum_nonneg fun k _ => hterm k
    have h2 : lam * (D.ctilde ⬝ᵥ x) < lam * D.cstar := mul_lt_mul_of_pos_left hlt hlam
    linarith
  have hzero : ∑ k, x k * (D.β k + lam * D.ctilde k - g₀) = 0 := by
    have h1 : 0 ≤ ∑ k, x k * (D.β k + lam * D.ctilde k - g₀) := Finset.sum_nonneg fun k _ => hterm k
    rw [hc] at hlx
    rw [hsum, hc]
    linarith
  have hk0 : ∀ k, x k * (D.β k + lam * D.ctilde k - g₀) = 0 :=
    fun k => (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hterm k).1 hzero k (Finset.mem_univ k)
  refine huniq x hx.1 (fun k hk => ?_) hc
  rcases mul_eq_zero.1 (hk0 k) with h | h
  · exact h
  · exact absurd (hgeq k (by linarith)) hk

-- The transmission levels indexed by `ℕ`, extended by `0`.
private noncomputable def bN (m : ℕ) : ℝ := if h : m < n then D.β ⟨m, h⟩ else 0

-- The cost differentials indexed by `ℕ`, extended by `0`.
private noncomputable def eN (m : ℕ) : ℝ := if h : m < n then D.ctilde ⟨m, h⟩ else 0

-- The slope `(c̃ m - c̃ (m + 1)) / (β (m + 1) - β m)`.
private noncomputable def sN (m : ℕ) : ℝ := (D.eN m - D.eN (m + 1)) / (D.bN (m + 1) - D.bN m)

omit [NeZero n] in
private theorem bN_val (k : Fin n) : D.bN k.val = D.β k := by simp [bN]

private theorem eN_val (k : Fin n) : D.eN k.val = D.ctilde k := by simp [eN]

variable {D}

omit [NeZero n] in
private theorem bN_lt (hβ : StrictMono D.β) {m : ℕ} (hm : m + 1 < n) : D.bN m < D.bN (m + 1) := by
  simp only [bN, dite_eq_left hm, dite_eq_left (show m < n by omega)]
  exact hβ (Fin.mk_lt_mk.2 (Nat.lt_succ_self m))

private theorem eN_lt (hc : StrictAnti D.c) {m : ℕ} (hm : m + 1 < n) : D.eN (m + 1) < D.eN m := by
  simp only [eN, dite_eq_left hm, dite_eq_left (show m < n by omega), ctilde]
  have := hc (Fin.mk_lt_mk.2 (Nat.lt_succ_self m) : (⟨m, by omega⟩ : Fin n) < ⟨m + 1, hm⟩)
  linarith

private theorem sN_pos (hβ : StrictMono D.β) (hc : StrictAnti D.c) {m : ℕ} (hm : m + 1 < n) :
    0 < D.sN m :=
  div_pos (by linarith [eN_lt hc hm]) (by linarith [bN_lt hβ hm])

private theorem sN_succ_lt (hconv : ∀ i j k : Fin n, j.val = i.val + 1 → k.val = j.val + 1 →
      (D.c j - D.c k) / (D.β k - D.β j) < (D.c i - D.c j) / (D.β j - D.β i))
    {m : ℕ} (hm : m + 2 < n) : D.sN (m + 1) < D.sN m := by
  have h := hconv ⟨m, by omega⟩ ⟨m + 1, by omega⟩ ⟨m + 2, hm⟩ rfl rfl
  simp only [sN, eN, bN, ctilde, dite_eq_left hm, dite_eq_left (show m + 1 < n by omega),
    dite_eq_left (show m < n by omega)]
  have e1 : D.c ⟨m + 1, by omega⟩ - D.c ⊤ - (D.c ⟨m + 1 + 1, hm⟩ - D.c ⊤) =
      D.c ⟨m + 1, by omega⟩ - D.c ⟨m + 2, hm⟩ := by ring
  have e2 : D.c ⟨m, by omega⟩ - D.c ⊤ - (D.c ⟨m + 1, by omega⟩ - D.c ⊤) =
      D.c ⟨m, by omega⟩ - D.c ⟨m + 1, by omega⟩ := by ring
  rw [e1, e2]
  exact h

private theorem sN_lt_of_lt (hconv : ∀ i j k : Fin n, j.val = i.val + 1 → k.val = j.val + 1 →
      (D.c j - D.c k) / (D.β k - D.β j) < (D.c i - D.c j) / (D.β j - D.β i))
    {m m' : ℕ} (hmm' : m < m') (hm' : m' + 1 < n) : D.sN m' < D.sN m :=
  chain_lt hmm' fun l _ hl => sN_succ_lt hconv (by omega)

-- The increment of `β + λ c̃` between consecutive strategies.
private theorem gN_succ_sub (hβ : StrictMono D.β) (lam : ℝ) {m : ℕ} (hm : m + 1 < n) :
    (D.bN (m + 1) + lam * D.eN (m + 1)) - (D.bN m + lam * D.eN m) =
      (D.bN (m + 1) - D.bN m) * (1 - lam * D.sN m) := by
  have h := bN_lt hβ hm
  simp only [sN]
  field_simp
  ring

/-- The supporting-line data of Case I at consecutive strategies `i`, `j`: the state
`a e_i + (1 - a) e_j`, `a = (c* - c̃ j) / (c̃ i - c̃ j)`, is the unique optimal state. -/
private theorem caseI_unique (hβ : StrictMono D.β) (hc : StrictAnti D.c)
    (hconv : ∀ i j k : Fin n, j.val = i.val + 1 → k.val = j.val + 1 →
      (D.c j - D.c k) / (D.β k - D.β j) < (D.c i - D.c j) / (D.β j - D.β i))
    {i j : Fin n} (hij : j.val = i.val + 1) (hj : D.ctilde j < D.cstar)
    (hi : D.cstar < D.ctilde i) :
    D.IsOptimal (fun k => if k = i then (D.cstar - D.ctilde j) / (D.ctilde i - D.ctilde j)
        else if k = j then 1 - (D.cstar - D.ctilde j) / (D.ctilde i - D.ctilde j) else 0) ∧
      ∀ x, D.IsOptimal x → x = fun k => if k = i then
        (D.cstar - D.ctilde j) / (D.ctilde i - D.ctilde j)
        else if k = j then 1 - (D.cstar - D.ctilde j) / (D.ctilde i - D.ctilde j) else 0 := by
  set a := (D.cstar - D.ctilde j) / (D.ctilde i - D.ctilde j) with ha
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  have hin : i.val + 1 < n := by rw [← hij]; exact j.isLt
  have hcij : 0 < D.ctilde i - D.ctilde j := by linarith
  have ha0 : 0 < a := div_pos (by linarith) hcij
  have ha1 : a < 1 := (div_lt_one hcij).2 (by linarith)
  have hsi := sN_pos hβ hc hin
  set lam := 1 / D.sN i.val with hlam
  have hlam0 : 0 < lam := by positivity
  set g : ℕ → ℝ := fun m => D.bN m + lam * D.eN m with hg
  have hgk : ∀ k : Fin n, g k.val = D.β k + lam * D.ctilde k := fun k => by
    simp only [g, bN_val, eN_val]
  -- the increments of `g`
  have hinc : ∀ m, m + 1 < n → g (m + 1) - g m = (D.bN (m + 1) - D.bN m) * (1 - lam * D.sN m) :=
    fun m hm => gN_succ_sub hβ lam hm
  have hdec : ∀ m, m < i.val → g (m + 1) < g m := by
    intro m hm
    have hm1 : m + 1 < n := by omega
    have h1 := hinc m hm1
    have h2 : D.sN i.val < D.sN m := sN_lt_of_lt hconv hm hin
    have h3 : 1 < lam * D.sN m := by
      rw [hlam, one_div, inv_mul_eq_div, one_lt_div hsi]; exact h2
    have h4 := bN_lt hβ hm1
    nlinarith
  have hinc' : ∀ m, j.val ≤ m → m + 1 < n → g m < g (m + 1) := by
    intro m hm hm1
    have h1 := hinc m hm1
    have h2 : D.sN m < D.sN i.val := sN_lt_of_lt hconv (by omega) hm1
    have h3 : lam * D.sN m < 1 := by
      rw [hlam, one_div, inv_mul_eq_div, div_lt_one hsi]; exact h2
    have h4 := bN_lt hβ hm1
    nlinarith
  have heq : g (i.val + 1) = g i.val := by
    have h1 := hinc i.val hin
    have h3 : lam * D.sN i.val = 1 := by rw [hlam]; field_simp
    rw [h3, sub_self, mul_zero] at h1
    linarith
  have hgj : g j.val = g i.val := by rw [hij]; exact heq
  -- `g k ≥ g i`, with equality exactly at `i` and `j`
  have hlow : ∀ k : Fin n, k.val < i.val → g i.val < g k.val := fun k hk =>
    chain_lt hk fun m _ hm => hdec m hm
  have hhigh : ∀ k : Fin n, j.val < k.val → g i.val < g k.val := by
    intro k hk
    have := chain_lt (g := fun m => -g m) hk fun m hm1 hm2 => by
      simp only [neg_lt_neg_iff]; exact hinc' m hm1 (by omega)
    simp only [neg_lt_neg_iff] at this
    rw [← hgj]; exact this
  have hcases : ∀ k : Fin n, k = i ∨ k = j ∨ k.val < i.val ∨ j.val < k.val := by
    intro k
    rcases lt_trichotomy k.val i.val with h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl (Fin.ext h)
    · rcases lt_or_eq_of_le (show j.val ≤ k.val by omega) with h' | h'
      · exact Or.inr (Or.inr (Or.inr h'))
      · exact Or.inr (Or.inl (Fin.ext h'.symm))
  set xh : Fin n → ℝ := fun k => if k = i then a else if k = j then 1 - a else 0 with hxh
  have hxh_sum : ∀ f : Fin n → ℝ, ∑ k, xh k * f k = a * f i + (1 - a) * f j := by
    intro f
    rw [Fintype.sum_eq_add i j hne fun k hk => by simp [xh, hk.1, hk.2]]
    simp [xh, hne.symm]
  refine D.isOptimal_unique (lam := lam) (g₀ := g i.val) (Sp := fun k => k = i ∨ k = j)
    hlam0 (fun k => ?_) (fun k hk => ?_) (fun k hk => ?_) ⟨fun k => ?_, ?_⟩ ?_ (fun k hk => ?_)
    (fun x hx hsupp hxc => ?_)
  · rw [← hgk]
    rcases hcases k with h | h | h | h
    · rw [h]
    · rw [h, hgj]
    · exact (hlow k h).le
    · exact (hhigh k h).le
  · rw [← hgk] at hk
    rcases hcases k with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hk (hlow k h).ne'
    · exact absurd hk (hhigh k h).ne'
  · rw [← hgk]
    rcases hk with h | h
    · rw [h]
    · rw [h, hgj]
  · simp only [xh]
    split_ifs <;> linarith
  · have := hxh_sum (fun _ => 1)
    simp only [mul_one] at this
    rw [this]; ring
  · have := hxh_sum D.ctilde
    simp only [dotProduct] at this ⊢
    rw [show ∑ k, D.ctilde k * xh k = ∑ k, xh k * D.ctilde k from
      Finset.sum_congr rfl fun k _ => mul_comm _ _, this, ha]
    field_simp
    ring
  · simp only [xh]
    push Not at hk
    simp [hk.1, hk.2]
  · -- a state supported on `{i, j}` with `c̃ ⬝ᵥ x = c*` is `x̂`
    have hsum : ∀ f : Fin n → ℝ, ∑ k, x k * f k = x i * f i + x j * f j := by
      intro f
      rw [Fintype.sum_eq_add i j hne fun k hk => by rw [hsupp k (by tauto), zero_mul]]
    have h1 := hsum (fun _ => 1)
    simp only [mul_one] at h1
    rw [hx.2] at h1
    have h2 := hsum D.ctilde
    have hxc' : ∑ k, x k * D.ctilde k = D.cstar := by
      rw [← hxc]; simp only [dotProduct]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hxc'] at h2
    have hxi : x i = a := by
      rw [ha, eq_div_iff hcij.ne']
      have : x j = 1 - x i := by linarith
      rw [this] at h2
      linarith
    funext k
    simp only [xh]
    by_cases hk : k = i
    · rw [ite_eq_left hk, hk, hxi]
    · rw [ite_eq_right hk]
      by_cases hk' : k = j
      · rw [ite_eq_left hk', hk']; linarith
      · rw [ite_eq_right hk']; exact hsupp k (by tauto)

/-- The supporting-line data of Case II at a strategy `i` with `0 < i < ⊤`: `e_i` is the unique
optimal state. -/
private theorem caseII_unique (hβ : StrictMono D.β) (hc : StrictAnti D.c)
    (hconv : ∀ i j k : Fin n, j.val = i.val + 1 → k.val = j.val + 1 →
      (D.c j - D.c k) / (D.β k - D.β j) < (D.c i - D.c j) / (D.β j - D.β i))
    {i : Fin n} (hi0 : 0 < i.val) (hin : i.val + 1 < n) (hic : D.cstar = D.ctilde i) :
    D.IsOptimal (Pi.single i 1) ∧ ∀ x, D.IsOptimal x → x = Pi.single i 1 := by
  have hs1 := sN_pos hβ hc (show i.val - 1 + 1 < n by omega)
  have hs2 := sN_pos hβ hc hin
  have hs12 : D.sN i.val < D.sN (i.val - 1) := sN_lt_of_lt hconv (by omega) hin
  set lam := (1 / D.sN (i.val - 1) + 1 / D.sN i.val) / 2 with hlam
  have hinv : 1 / D.sN (i.val - 1) < 1 / D.sN i.val := one_div_lt_one_div_of_lt hs2 hs12
  have hlam0 : 0 < lam := by positivity
  have hlam1 : 1 / D.sN (i.val - 1) < lam := by rw [hlam]; linarith
  have hlam2 : lam < 1 / D.sN i.val := by rw [hlam]; linarith
  set g : ℕ → ℝ := fun m => D.bN m + lam * D.eN m with hg
  have hgk : ∀ k : Fin n, g k.val = D.β k + lam * D.ctilde k := fun k => by
    simp only [g, bN_val, eN_val]
  have hinc : ∀ m, m + 1 < n → g (m + 1) - g m = (D.bN (m + 1) - D.bN m) * (1 - lam * D.sN m) :=
    fun m hm => gN_succ_sub hβ lam hm
  have hdec : ∀ m, m < i.val → g (m + 1) < g m := by
    intro m hm
    have hm1 : m + 1 < n := by omega
    have h1 := hinc m hm1
    have h2 : D.sN (i.val - 1) ≤ D.sN m := by
      rcases lt_or_eq_of_le (show m ≤ i.val - 1 by omega) with h | h
      · exact (sN_lt_of_lt hconv h (by omega)).le
      · rw [h]
    have h3 : 1 < lam * D.sN m := by
      have : 1 < lam * D.sN (i.val - 1) := by
        rw [div_lt_iff₀ hs1] at hlam1; linarith
      nlinarith
    have h4 := bN_lt hβ hm1
    nlinarith
  have hinc' : ∀ m, i.val ≤ m → m + 1 < n → g m < g (m + 1) := by
    intro m hm hm1
    have h1 := hinc m hm1
    have h2 : D.sN m ≤ D.sN i.val := by
      rcases lt_or_eq_of_le hm with h | h
      · exact (sN_lt_of_lt hconv h hm1).le
      · rw [h]
    have h3 : lam * D.sN m < 1 := by
      have : lam * D.sN i.val < 1 := by
        rw [lt_div_iff₀ hs2] at hlam2; linarith
      nlinarith
    have h4 := bN_lt hβ hm1
    nlinarith
  have hlow : ∀ k : Fin n, k.val < i.val → g i.val < g k.val := fun k hk =>
    chain_lt hk fun m _ hm => hdec m hm
  have hhigh : ∀ k : Fin n, i.val < k.val → g i.val < g k.val := by
    intro k hk
    have := chain_lt (g := fun m => -g m) hk fun m hm1 hm2 => by
      simp only [neg_lt_neg_iff]; exact hinc' m hm1 (by omega)
    simpa only [neg_lt_neg_iff] using this
  have hcases : ∀ k : Fin n, k = i ∨ k.val < i.val ∨ i.val < k.val := by
    intro k
    rcases lt_trichotomy k.val i.val with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inr h)
  refine D.isOptimal_unique (lam := lam) (g₀ := g i.val) (Sp := fun k => k = i)
    hlam0 (fun k => ?_) (fun k hk => ?_) (fun k hk => ?_) ⟨fun k => ?_, ?_⟩ ?_ (fun k hk => ?_)
    (fun x hx hsupp hxc => ?_)
  · rw [← hgk]
    rcases hcases k with h | h | h
    · rw [h]
    · exact (hlow k h).le
    · exact (hhigh k h).le
  · rw [← hgk] at hk
    rcases hcases k with h | h | h
    · exact h
    · exact absurd hk (hlow k h).ne'
    · exact absurd hk (hhigh k h).ne'
  · rw [← hgk, hk]
  · simp only [Pi.single_apply]; split_ifs <;> norm_num
  · simp
  · rw [dotProduct, Fintype.sum_eq_single i fun l hl => by simp [hl], Pi.single_eq_same, mul_one,
      hic]
  · simp [hk]
  · funext k
    by_cases hk : k = i
    · subst hk
      have h1 := hx.2
      rw [Fintype.sum_eq_single k fun l hl => hsupp l hl] at h1
      simp [h1]
    · simp [hk, hsupp k hk]

-- Outside Case II, `c*` lies strictly between two consecutive cost differentials.
private theorem exists_caseI (hc0 : 0 < D.cstar) (hc1 : D.cstar < D.ctilde 0)
    (hI : ¬ D.IsCaseII) :
    ∃ i j : Fin n, j.val = i.val + 1 ∧ D.ctilde j < D.cstar ∧ D.cstar < D.ctilde i := by
  have htop : D.ctilde ⊤ = 0 := by simp [ctilde]
  have hex : ∃ m, m < n ∧ D.eN m ≤ D.cstar := ⟨(⊤ : Fin n).val, (⊤ : Fin n).isLt, by
    rw [eN_val, htop]; exact hc0.le⟩
  classical
  set m := Nat.find hex with hm
  have hmspec := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0
    have := hmspec.2
    rw [← hm, h0, show (0 : ℕ) = (0 : Fin n).val from rfl, eN_val] at this
    linarith
  have hmin := Nat.find_min hex (show m - 1 < m by omega)
  push Not at hmin
  have hmn : m < n := hmspec.1
  refine ⟨⟨m - 1, by omega⟩, ⟨m, hmn⟩, by simp; omega, ?_, ?_⟩
  · have h1 : D.eN m ≤ D.cstar := hmspec.2
    rw [show m = (⟨m, hmn⟩ : Fin n).val from rfl, eN_val] at h1
    rcases h1.lt_or_eq with h | h
    · exact h
    · exact absurd ⟨_, h.symm⟩ hI
  · have h1 := hmin (by omega)
    rw [show m - 1 = (⟨m - 1, by omega⟩ : Fin n).val from rfl, eN_val] at h1
    exact h1

-- In Case II, the index of `c*` is neither the first nor the last strategy.
private theorem caseII_bounds (hc0 : 0 < D.cstar)
    (hc1 : D.cstar < D.ctilde 0) {i : Fin n} (hic : D.cstar = D.ctilde i) :
    0 < i.val ∧ i.val + 1 < n := by
  constructor
  · by_contra h
    push Not at h
    have : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    rw [this] at hic; linarith
  · by_contra h
    push Not at h
    have : i = ⊤ := Fin.ext (by simp; omega)
    rw [this] at hic
    simp [ctilde] at hic
    linarith

/-- **The optimal endemic transmission rate has a unique minimizer.** Let `β` be strictly
increasing and `c` strictly decreasing, with the convexity condition
`(c j - c k) / (β k - β j) < (c i - c j) / (β j - β i)` for consecutive strategies `i, j, k`, and
let `0 < c* < c̃ 0`. Then exactly one state attains the optimal endemic transmission rate.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Definition 2 (the optimal endemic
transmission rate (5)) and Remark 3 (the unique minimizer (7) under Assumption 1). -/
theorem exists_unique_isOptimal (hβ : StrictMono D.β) (hc : StrictAnti D.c)
    (hconv : ∀ i j k : Fin n, j.val = i.val + 1 → k.val = j.val + 1 →
      (D.c j - D.c k) / (D.β k - D.β j) < (D.c i - D.c j) / (D.β j - D.β i))
    (hc0 : 0 < D.cstar) (hc1 : D.cstar < D.ctilde 0) : ∃! x, D.IsOptimal x := by
  by_cases hII : D.IsCaseII
  · obtain ⟨i, hic⟩ := hII
    obtain ⟨hi0, hin⟩ := caseII_bounds hc0 hc1 hic
    obtain ⟨h1, h2⟩ := caseII_unique hβ hc hconv hi0 hin hic
    exact ⟨_, h1, h2⟩
  · obtain ⟨i, j, hij, hj, hi⟩ := exists_caseI hc0 hc1 hII
    obtain ⟨h1, h2⟩ := caseI_unique hβ hc hconv hij hj hi
    exact ⟨_, h1, h2⟩

section Admissible

variable (hD : D.IsAdmissible)
include hD

/-- **The optimal population state attains the optimal endemic transmission rate.** For admissible
data, `x*` satisfies `Data.IsOptimal`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Remark 3 (the minimizer `x*` of (7)). -/
theorem isOptimal_xstar : D.IsOptimal D.xstar := by
  have h := D.exists_unique_isOptimal hD.strictMono_β hD.strictAnti_c hD.convex hD.cstar_pos
    hD.cstar_lt
  have hex : ∃ x, D.IsOptimal x := h.exists
  rw [xstar, dite_eq_left hex]
  exact hex.choose_spec

-- In Case II at `i`, `x* = e_i`, with `0 < i < ⊤`.
private theorem xstar_caseII {i : Fin n} (hic : D.cstar = D.ctilde i) :
    0 < i.val ∧ i.val + 1 < n ∧ D.xstar = Pi.single i 1 := by
  obtain ⟨hi0, hin⟩ := caseII_bounds hD.cstar_pos hD.cstar_lt hic
  exact ⟨hi0, hin, (caseII_unique hD.strictMono_β hD.strictAnti_c hD.convex hi0 hin hic).2 _
    (D.isOptimal_xstar hD)⟩

-- Outside Case II, `x* = a e_i + (1 - a) e_j` for consecutive `i, j` with `c̃ j < c* < c̃ i`,
-- `a = (c* - c̃ j) / (c̃ i - c̃ j) ∈ (0, 1)`.
private theorem xstar_caseI (hI : ¬ D.IsCaseII) :
    ∃ i j : Fin n, j.val = i.val + 1 ∧ D.ctilde j < D.cstar ∧ D.cstar < D.ctilde i ∧
      0 < (D.cstar - D.ctilde j) / (D.ctilde i - D.ctilde j) ∧
      (D.cstar - D.ctilde j) / (D.ctilde i - D.ctilde j) < 1 ∧
      D.xstar = fun k => if k = i then (D.cstar - D.ctilde j) / (D.ctilde i - D.ctilde j)
        else if k = j then 1 - (D.cstar - D.ctilde j) / (D.ctilde i - D.ctilde j) else 0 := by
  obtain ⟨i, j, hij, hj, hi⟩ := exists_caseI hD.cstar_pos hD.cstar_lt hI
  have hcij : 0 < D.ctilde i - D.ctilde j := by linarith
  refine ⟨i, j, hij, hj, hi, div_pos (by linarith) hcij, (div_lt_one hcij).2 (by linarith), ?_⟩
  exact (caseI_unique hD.strictMono_β hD.strictAnti_c hD.convex hij hj hi).2 _
    (D.isOptimal_xstar hD)

/-- **The optimal population state uses the whole budget.** For admissible data, `c̃ ⬝ᵥ x* = c*`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Remark 3 (the explicit form of `x*` in
Cases I and II), from which it is derived here. -/
theorem ctilde_dotProduct_xstar : D.ctilde ⬝ᵥ D.xstar = D.cstar := by
  by_cases hII : D.IsCaseII
  · obtain ⟨i, hic⟩ := hII
    obtain ⟨-, -, hx⟩ := D.xstar_caseII hD hic
    rw [hx, dotProduct, Fintype.sum_eq_single i fun l hl => by simp [hl], Pi.single_eq_same,
      mul_one, hic]
  · obtain ⟨i, j, hij, hj, hi, -, -, hx⟩ := D.xstar_caseI hD hII
    have hne : i ≠ j := fun h => by rw [h] at hij; omega
    have hcij : D.ctilde i - D.ctilde j ≠ 0 := by linarith
    rw [hx, dotProduct, Fintype.sum_eq_add i j hne fun k hk => by simp [hk.1, hk.2]]
    simp only [ite_true, hne.symm, ite_false]
    field_simp
    ring

/-- **The optimal endemic transmission rate lies strictly between the extreme levels.** For
admissible data, `β 0 < β* < β ⊤`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Remark 3 (`β_{i*} < β* < β_{i*+1}` in
Case I and `β* = β_{i*}` with `1 < i* < n` in Case II), from which it is derived here. -/
theorem betaStar_mem_Ioo : D.β 0 < D.betaStar ∧ D.betaStar < D.β ⊤ := by
  have hβ := hD.strictMono_β
  by_cases hII : D.IsCaseII
  · obtain ⟨i, hic⟩ := hII
    obtain ⟨hi0, hin, hx⟩ := D.xstar_caseII hD hic
    have hb : D.betaStar = D.β i := by
      rw [betaStar, hx, dotProduct, Fintype.sum_eq_single i fun l hl => by simp [hl],
        Pi.single_eq_same, mul_one]
    rw [hb]
    exact ⟨hβ (Fin.lt_def.2 (by simpa using hi0)), hβ (Fin.lt_def.2 (by simp; omega))⟩
  · obtain ⟨i, j, hij, hj, hi, ha0, ha1, hx⟩ := D.xstar_caseI hD hII
    have hne : i ≠ j := fun h => by rw [h] at hij; omega
    set a := (D.cstar - D.ctilde j) / (D.ctilde i - D.ctilde j)
    have hb : D.betaStar = a * D.β i + (1 - a) * D.β j := by
      rw [betaStar, hx, dotProduct, Fintype.sum_eq_add i j hne fun k hk => by simp [hk.1, hk.2]]
      simp only [ite_true, hne.symm, ite_false]
      ring
    have hij' : D.β i < D.β j := hβ (Fin.lt_def.2 (by omega))
    have h0i : D.β 0 ≤ D.β i := hβ.monotone (Fin.zero_le i)
    have hjt : D.β j ≤ D.β ⊤ := hβ.monotone le_top
    rw [hb]
    constructor <;> nlinarith

end Admissible

/-! ### Best responses to the payoffs of the mechanism -/

-- The constant part `r* - c` of the payoff: `-c ⊤`, minus `ρ*` off the support of `x*`.
private theorem rstar_sub_c_apply (k : Fin n) :
    (D.rstar - D.c) k = -D.c ⊤ - if D.xstar k = 0 then D.ρ else 0 := by
  simp only [Pi.sub_apply, rstar, ctilde]
  split_ifs <;> ring

/-- **The payoff along the planner's state.** For the data of the game and a planner state `q`,
`p = q β + (r* - c)`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 3.4, (13e) (`p = q β + rᵒ` with
`rᵒ := r* - c`). -/
theorem payoff_eq (q : ℝ) : D.payoff q = q • D.β + (D.rstar - D.c) := by
  simp only [payoff, add_sub_assoc]

omit [NeZero n] in
-- A state supported on strategies `≥ j` has `β ⬝ᵥ y ≥ β j`.
private theorem le_dotProduct_of_support (hβ : StrictMono D.β) {y : Fin n → ℝ}
    (hy : y ∈ simplex (Fin n)) {j : Fin n} (h : ∀ k, 0 < y k → j ≤ k) : D.β j ≤ D.β ⬝ᵥ y := by
  calc D.β j = ∑ k, y k * D.β j := by rw [← Finset.sum_mul, hy.2, one_mul]
    _ ≤ ∑ k, D.β k * y k := Finset.sum_le_sum fun k _ => by
        rcases (hy.1 k).lt_or_eq with hk | hk
        · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hβ.monotone (h k hk)) (hy.1 k)
        · rw [← hk]; simp

omit [NeZero n] in
-- A state supported on strategies `≤ j` has `β ⬝ᵥ y ≤ β j`.
private theorem dotProduct_le_of_support (hβ : StrictMono D.β) {y : Fin n → ℝ}
    (hy : y ∈ simplex (Fin n)) {j : Fin n} (h : ∀ k, 0 < y k → k ≤ j) : D.β ⬝ᵥ y ≤ D.β j := by
  calc ∑ k, D.β k * y k ≤ ∑ k, y k * D.β j := Finset.sum_le_sum fun k _ => by
        rcases (hy.1 k).lt_or_eq with hk | hk
        · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hβ.monotone (h k hk)) (hy.1 k)
        · rw [← hk]; simp
    _ = D.β j := by rw [← Finset.sum_mul, hy.2, one_mul]

omit [NeZero n] in
-- A state supported on `{i}` is `e_i`.
private theorem eq_single_of_support {y : Fin n → ℝ} (hy : y ∈ simplex (Fin n)) {i : Fin n}
    (h : ∀ k, 0 < y k → k = i) : y = Pi.single i 1 := by
  have h0 : ∀ k, k ≠ i → y k = 0 := fun k hk =>
    le_antisymm (not_lt.1 fun hpos => hk (h k hpos)) (hy.1 k)
  have h1 : y i = 1 := by
    rw [← hy.2, Fintype.sum_eq_single i fun k hk => h0 k hk]
  funext k
  by_cases hk : k = i
  · subst hk; simp [h1]
  · simp [hk, h0 k hk]

omit [NeZero n] in
private theorem dotProduct_single (v : Fin n → ℝ) (i : Fin n) : v ⬝ᵥ Pi.single i 1 = v i := by
  rw [dotProduct, Fintype.sum_eq_single i fun l hl => by simp [hl], Pi.single_eq_same, mul_one]

variable (D)

section Admissible

variable (hD : D.IsAdmissible)
include hD

/-- **Best responses to payoffs tilted towards transmission.** For admissible data there is a
level `βu > β*` such that, for all `a` and `b` with `b ≥ 0` and `b ζ₁* < a` (`ζ₁* = Data.qUpper`),
every best response `y` to the payoff `a β + b (r* - c)` has `β ⬝ᵥ y ≥ βu`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Appendix A, which uses best responses to
the normalized payoffs of (31)–(32) (Remark 8), with `ρ*` valid. This bound, for every `ρ* > 0`, is
not stated in the cited source. -/
theorem exists_upper_of_mem_bestResponses :
    ∃ βu, D.betaStar < βu ∧ ∀ a b : ℝ, 0 ≤ b → b * D.qUpper < a →
      ∀ y ∈ bestResponses (a • D.β + b • (D.rstar - D.c)), βu ≤ D.β ⬝ᵥ y := by
  have hβ := hD.strictMono_β
  have hρ := hD.ρ_pos
  obtain ⟨hb0, hbt⟩ := D.betaStar_mem_Ioo hD
  by_cases hII : D.IsCaseII
  · obtain ⟨i, hic⟩ := hII
    obtain ⟨hi0, hin, hx⟩ := D.xstar_caseII hD hic
    have hbi : D.betaStar = D.β i := by rw [betaStar, hx, dotProduct_single]
    have hit : i ≠ ⊤ := fun h => by
      have := congrArg Fin.val h; rw [Fin.val_top] at this; omega
    refine ⟨D.β ⊤, hbt, fun a b hb hab y hy => ?_⟩
    have hq : D.qUpper = D.ρ / (D.β ⊤ - D.betaStar) := by
      rw [qUpper, ite_eq_left ⟨i, hic⟩]
    rw [hq] at hab
    have hgap : 0 < D.β ⊤ - D.betaStar := by linarith
    have hbρ : b * D.ρ < a * (D.β ⊤ - D.betaStar) := by
      have := mul_lt_mul_of_pos_right hab hgap
      rwa [mul_assoc, div_mul_cancel₀ _ hgap.ne'] at this
    have ha : 0 < a := by
      have : 0 ≤ b * (D.ρ / (D.β ⊤ - D.betaStar)) := mul_nonneg hb (div_nonneg hρ.le hgap.le)
      linarith
    obtain ⟨hys, hymax⟩ := mem_bestResponses_iff.1 hy
    have hsupp : ∀ k, 0 < y k → k = ⊤ := by
      intro k hk
      by_contra hkt
      have hle := hymax k hk ⊤
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rstar_sub_c_apply, hx,
        Pi.single_apply, hit.symm, ite_false, ite_true] at hle
      have hkt' : D.β k < D.β ⊤ := hβ (lt_of_le_of_ne le_top hkt)
      by_cases hki : k = i
      · subst hki
        simp only [ite_true, one_ne_zero, ite_false] at hle
        rw [hbi] at hbρ
        nlinarith
      · simp only [hki, ite_false, ite_true] at hle
        nlinarith
    rw [eq_single_of_support hys hsupp, dotProduct_single]
  · obtain ⟨i, j, hij, hj, hi, ha0, ha1, hx⟩ := D.xstar_caseI hD hII
    have hne : i ≠ j := fun h => by rw [h] at hij; omega
    set a0 := (D.cstar - D.ctilde j) / (D.ctilde i - D.ctilde j)
    have hb : D.betaStar = a0 * D.β i + (1 - a0) * D.β j := by
      rw [betaStar, hx, dotProduct, Fintype.sum_eq_add i j hne fun k hk => by simp [hk.1, hk.2]]
      simp only [ite_true, hne.symm, ite_false]
      ring
    have hij' : D.β i < D.β j := hβ (Fin.lt_def.2 (by omega))
    refine ⟨D.β j, by rw [hb]; nlinarith, fun a b hb' hab y hy => ?_⟩
    have hq : D.qUpper = 0 := by rw [qUpper, ite_eq_right hII]
    rw [hq, mul_zero] at hab
    obtain ⟨hys, hymax⟩ := mem_bestResponses_iff.1 hy
    refine le_dotProduct_of_support hβ hys fun k hk => ?_
    by_contra hkj
    push Not at hkj
    have hle := hymax k hk j
    have hxj : D.xstar j ≠ 0 := by
      rw [hx]; simp only [hne.symm, ite_false, ite_true]; linarith
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rstar_sub_c_apply, hxj, ite_false]
      at hle
    have hkj' : D.β k < D.β j := hβ hkj
    have hr : (if D.xstar k = 0 then D.ρ else 0) ≥ 0 := by split_ifs <;> linarith
    nlinarith

/-- **Best responses to payoffs tilted against transmission.** For admissible data there is a
level `βl < β*` such that, for all `a` and `b` with `b ≥ 0` and `b ζ₂* < a` (`ζ₂* = Data.qLower`),
every best response `y` to the payoff `-a β + b (r* - c)` has `β ⬝ᵥ y ≤ βl`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Appendix A, which uses best responses to
the normalized payoffs of (31)–(32) (Remark 8), with `ρ*` valid. This bound, for every `ρ* > 0`, is
not stated in the cited source. -/
theorem exists_lower_of_mem_bestResponses :
    ∃ βl, βl < D.betaStar ∧ ∀ a b : ℝ, 0 ≤ b → b * D.qLower < a →
      ∀ y ∈ bestResponses ((-a) • D.β + b • (D.rstar - D.c)), D.β ⬝ᵥ y ≤ βl := by
  have hβ := hD.strictMono_β
  have hρ := hD.ρ_pos
  obtain ⟨hb0, hbt⟩ := D.betaStar_mem_Ioo hD
  by_cases hII : D.IsCaseII
  · obtain ⟨i, hic⟩ := hII
    obtain ⟨hi0, hin, hx⟩ := D.xstar_caseII hD hic
    have hbi : D.betaStar = D.β i := by rw [betaStar, hx, dotProduct_single]
    have hi0' : i ≠ 0 := fun h => by
      have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega
    refine ⟨D.β 0, hb0, fun a b hb hab y hy => ?_⟩
    have hq : D.qLower = D.ρ / (D.betaStar - D.β 0) := by
      rw [qLower, ite_eq_left ⟨i, hic⟩]
    rw [hq] at hab
    have hgap : 0 < D.betaStar - D.β 0 := by linarith
    have hbρ : b * D.ρ < a * (D.betaStar - D.β 0) := by
      have := mul_lt_mul_of_pos_right hab hgap
      rwa [mul_assoc, div_mul_cancel₀ _ hgap.ne'] at this
    have ha : 0 < a := by
      have : 0 ≤ b * (D.ρ / (D.betaStar - D.β 0)) := mul_nonneg hb (div_nonneg hρ.le hgap.le)
      linarith
    obtain ⟨hys, hymax⟩ := mem_bestResponses_iff.1 hy
    have hsupp : ∀ k, 0 < y k → k = 0 := by
      intro k hk
      by_contra hk0
      have hle := hymax k hk 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rstar_sub_c_apply, hx,
        Pi.single_apply, hi0'.symm, ite_false, ite_true] at hle
      have hk0' : D.β 0 < D.β k := hβ (lt_of_le_of_ne (Fin.zero_le k) (Ne.symm hk0))
      by_cases hki : k = i
      · subst hki
        simp only [ite_true, one_ne_zero, ite_false] at hle
        rw [hbi] at hbρ
        nlinarith
      · simp only [hki, ite_false, ite_true] at hle
        nlinarith
    rw [eq_single_of_support hys hsupp, dotProduct_single]
  · obtain ⟨i, j, hij, hj, hi, ha0, ha1, hx⟩ := D.xstar_caseI hD hII
    have hne : i ≠ j := fun h => by rw [h] at hij; omega
    set a0 := (D.cstar - D.ctilde j) / (D.ctilde i - D.ctilde j)
    have hb : D.betaStar = a0 * D.β i + (1 - a0) * D.β j := by
      rw [betaStar, hx, dotProduct, Fintype.sum_eq_add i j hne fun k hk => by simp [hk.1, hk.2]]
      simp only [ite_true, hne.symm, ite_false]
      ring
    have hij' : D.β i < D.β j := hβ (Fin.lt_def.2 (by omega))
    refine ⟨D.β i, by rw [hb]; nlinarith, fun a b hb' hab y hy => ?_⟩
    have hq : D.qLower = 0 := by rw [qLower, ite_eq_right hII]
    rw [hq, mul_zero] at hab
    obtain ⟨hys, hymax⟩ := mem_bestResponses_iff.1 hy
    refine dotProduct_le_of_support hβ hys fun k hk => ?_
    by_contra hki
    push Not at hki
    have hle := hymax k hk i
    have hxi : D.xstar i ≠ 0 := by
      rw [hx]; simp only [ite_true]; linarith
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rstar_sub_c_apply, hxi, ite_false]
      at hle
    have hki' : D.β i < D.β k := hβ hki
    have hr : (if D.xstar k = 0 then D.ρ else 0) ≥ 0 := by split_ifs <;> linarith
    nlinarith

-- `x*` is a best response to the stationary payoff `r* - c`.
private theorem xstar_mem_bestResponses_zero : D.xstar ∈ bestResponses (D.rstar - D.c) := by
  refine mem_bestResponses_iff.2 ⟨(D.isOptimal_xstar hD).1, fun k hk l => ?_⟩
  simp only [rstar_sub_c_apply, hk.ne', ite_false]
  have : (if D.xstar l = 0 then D.ρ else 0) ≥ 0 := by split_ifs <;> linarith [hD.ρ_pos]
  linarith

-- In Case II at `i`, every payoff `q β + r* - c` with `q ∈ 𝔔*` is largest at `i`.
private theorem payoff_le_caseII {i : Fin n} (hic : D.cstar = D.ctilde i) {q : ℝ}
    (hq : q ∈ D.Qstar) (l : Fin n) : D.payoff q l ≤ D.payoff q i := by
  have hβ := hD.strictMono_β
  have hρ := hD.ρ_pos
  obtain ⟨hi0, hin, hx⟩ := D.xstar_caseII hD hic
  have hbi : D.betaStar = D.β i := by rw [betaStar, hx, dotProduct_single]
  obtain ⟨hb0, hbt⟩ := D.betaStar_mem_Ioo hD
  rw [hbi] at hb0 hbt
  have hU : D.qUpper = D.ρ / (D.β ⊤ - D.β i) := by rw [qUpper, ite_eq_left ⟨i, hic⟩, hbi]
  have hL : D.qLower = D.ρ / (D.β i - D.β 0) := by rw [qLower, ite_eq_left ⟨i, hic⟩, hbi]
  obtain ⟨hq1, hq2⟩ := hq
  rw [hL] at hq1
  rw [hU] at hq2
  simp only [payoff_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rstar_sub_c_apply, hx,
    Pi.single_eq_same, one_ne_zero, ite_false, sub_zero]
  by_cases hli : l = i
  · rw [hli]; simp
  · simp only [Pi.single_apply, hli, ite_true, ite_false]
    have hgt : 0 < D.β ⊤ - D.β i := by linarith
    have hg0 : 0 < D.β i - D.β 0 := by linarith
    have key : q * (D.β l - D.β i) ≤ D.ρ := by
      rcases lt_or_gt_of_ne hli with hl | hl
      · -- `l < i`
        have h1 : D.β l < D.β i := hβ hl
        have h2 : D.β 0 ≤ D.β l := hβ.monotone (Fin.zero_le l)
        rcases le_or_gt 0 q with hq0 | hq0
        · nlinarith
        · have h3 : -q ≤ D.ρ / (D.β i - D.β 0) := by linarith
          have h4 : -q * (D.β i - D.β 0) ≤ D.ρ := by
            rwa [le_div_iff₀ hg0] at h3
          nlinarith
      · -- `l > i`
        have h1 : D.β i < D.β l := hβ hl
        have h2 : D.β l ≤ D.β ⊤ := hβ.monotone le_top
        rcases le_or_gt q 0 with hq0 | hq0
        · nlinarith
        · have h4 : q * (D.β ⊤ - D.β i) ≤ D.ρ := by
            rwa [le_div_iff₀ hgt] at hq2
          nlinarith
    linarith

/-- **Best responses at the optimal endemic transmission rate.** For admissible data, a state `y`
is a best response to the payoff `q β + r* - c` with `β ⬝ᵥ y = β*` exactly when `y = x*` and
`q ∈ 𝔔*`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 3.2 (for the chosen `r*`, `x*`
is the only best response to `r* - c` with `β ⬝ᵥ x = β*`) and Appendix A (Remark 9 and the
conclusion that such a pair lies in `{x*} × 𝔔*`), there with `ρ*` valid. The statement for every
`ρ* > 0` is not stated in the cited source. -/
theorem mem_bestResponses_payoff_iff {q : ℝ} {y : Fin n → ℝ} :
    (y ∈ bestResponses (D.payoff q) ∧ D.β ⬝ᵥ y = D.betaStar) ↔ (y = D.xstar ∧ q ∈ D.Qstar) := by
  have hβ := hD.strictMono_β
  have hρ := hD.ρ_pos
  obtain ⟨βu, hβu, hup⟩ := D.exists_upper_of_mem_bestResponses hD
  obtain ⟨βl, hβl, hlow⟩ := D.exists_lower_of_mem_bestResponses hD
  constructor
  · rintro ⟨hy, hyb⟩
    -- the planner's state lies in `𝔔*`
    have hq : q ∈ D.Qstar := by
      rw [payoff_eq] at hy
      constructor
      · by_contra hlt
        push Not at hlt
        have := hlow (-q) 1 zero_le_one (by linarith) y (by simpa using hy)
        linarith
      · by_contra hlt
        push Not at hlt
        have := hup q 1 zero_le_one (by linarith) y (by simpa using hy)
        linarith
    refine ⟨?_, hq⟩
    obtain ⟨hys, hymax⟩ := mem_bestResponses_iff.1 hy
    by_cases hII : D.IsCaseII
    · obtain ⟨i, hic⟩ := hII
      obtain ⟨hi0, hin, hx⟩ := D.xstar_caseII hD hic
      have hbi : D.betaStar = D.β i := by rw [betaStar, hx, dotProduct_single]
      rw [hx]
      -- `y k q (β k - β i) = y k ρ* [k ≠ i]`
      have hterm : ∀ k, y k * (q * (D.β k - D.β i)) = y k * (if k = i then 0 else D.ρ) := by
        intro k
        rcases (hys.1 k).lt_or_eq with hk | hk
        · by_cases hki : k = i
          · subst hki; simp
          · have h1 := hymax k hk i
            have h2 := D.payoff_le_caseII hD hic hq k
            have heq : D.payoff q k = D.payoff q i := le_antisymm h2 h1
            simp only [payoff_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rstar_sub_c_apply,
              hx, Pi.single_apply, hki, ite_true, ite_false,
              one_ne_zero, sub_zero] at heq
            rw [ite_eq_right hki]
            congr 1
            linarith
        · rw [← hk]; ring
      have hsum1 : ∑ k, y k * (q * (D.β k - D.β i)) = 0 := by
        have : ∑ k, y k * (q * (D.β k - D.β i)) = q * (D.β ⬝ᵥ y - D.β i) := by
          simp only [dotProduct, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
          rw [← Finset.sum_mul, hys.2]
          congr 1
          · exact Finset.sum_congr rfl fun k _ => by ring
          · ring
        rw [this, hyb, hbi, sub_self, mul_zero]
      have hsum2 : ∑ k, y k * (if k = i then 0 else D.ρ) = D.ρ * (1 - y i) := by
        have : ∀ k, y k * (if k = i then 0 else D.ρ) =
            D.ρ * y k - D.ρ * (if k = i then y k else 0) := by
          intro k; split_ifs <;> ring
        simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hys.2, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        ring
      have hyi : y i = 1 := by
        have h := hsum1
        simp only [hterm] at h
        rw [hsum2] at h
        rcases mul_eq_zero.1 h with h' | h'
        · linarith
        · linarith
      refine eq_single_of_support hys fun k hk => ?_
      by_contra hki
      have : y i + y k ≤ ∑ l, y l := by
        rw [← Finset.sum_pair (f := y) (Ne.symm hki)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun l _ _ => hys.1 l
      rw [hys.2, hyi] at this
      linarith
    · obtain ⟨i, j, hij, hj, hi, ha0, ha1, hx⟩ := D.xstar_caseI hD hII
      have hne : i ≠ j := fun h => by rw [h] at hij; omega
      have hq0 : q = 0 := by
        have hU : D.qUpper = 0 := by rw [qUpper, ite_eq_right hII]
        have hL : D.qLower = 0 := by rw [qLower, ite_eq_right hII]
        obtain ⟨h1, h2⟩ := hq
        rw [hL] at h1; rw [hU] at h2
        linarith
      subst hq0
      set a0 := (D.cstar - D.ctilde j) / (D.ctilde i - D.ctilde j)
      have hxi : D.xstar i ≠ 0 := by rw [hx]; simp only [ite_true]; linarith
      -- the support of `y` is in `{i, j}`
      have hsupp : ∀ k, k ≠ i → k ≠ j → y k = 0 := by
        intro k hki hkj
        by_contra hk
        have hk' : 0 < y k := lt_of_le_of_ne (hys.1 k) (Ne.symm hk)
        have h1 := hymax k hk' i
        have hxk : D.xstar k = 0 := by rw [hx]; simp [hki, hkj]
        simp only [payoff_eq, zero_smul, zero_add, rstar_sub_c_apply, hxi, hxk, ite_false,
          ite_true] at h1
        linarith
      have hsum : ∀ f : Fin n → ℝ, ∑ k, y k * f k = y i * f i + y j * f j := fun f =>
        Fintype.sum_eq_add i j hne fun k hk => by rw [hsupp k hk.1 hk.2, zero_mul]
      have h1 := hsum fun _ => 1
      simp only [mul_one] at h1
      rw [hys.2] at h1
      have h2 : D.β ⬝ᵥ y = y i * D.β i + y j * D.β j := by
        rw [dotProduct, ← hsum]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hb : D.betaStar = a0 * D.β i + (1 - a0) * D.β j := by
        rw [betaStar, hx, dotProduct, Fintype.sum_eq_add i j hne fun k hk => by simp [hk.1, hk.2]]
        simp only [ite_true, hne.symm, ite_false]
        ring
      have hij' : D.β i < D.β j := hβ (Fin.lt_def.2 (by omega))
      have hyi : y i = a0 := by
        have hyj : y j = 1 - y i := by linarith
        rw [h2, hyj, hb] at hyb
        have : (y i - a0) * (D.β i - D.β j) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · linarith
      rw [hx]
      funext k
      by_cases hki : k = i
      · rw [hki, ite_eq_left rfl, hyi]
      · rw [ite_eq_right hki]
        by_cases hkj : k = j
        · rw [hkj, ite_eq_left rfl]; linarith
        · rw [ite_eq_right hkj]; exact hsupp k hki hkj
  · rintro ⟨rfl, hq⟩
    refine ⟨?_, rfl⟩
    by_cases hII : D.IsCaseII
    · obtain ⟨i, hic⟩ := hII
      obtain ⟨hi0, hin, hx⟩ := D.xstar_caseII hD hic
      refine mem_bestResponses_iff.2 ⟨(D.isOptimal_xstar hD).1, fun k hk l => ?_⟩
      have hki : k = i := by
        by_contra h; rw [hx, Pi.single_apply, ite_eq_right h] at hk; exact lt_irrefl _ hk
      rw [hki]
      exact D.payoff_le_caseII hD hic hq l
    · have hq0 : q = 0 := by
        have hU : D.qUpper = 0 := by rw [qUpper, ite_eq_right hII]
        have hL : D.qLower = 0 := by rw [qLower, ite_eq_right hII]
        obtain ⟨h1, h2⟩ := hq
        rw [hL] at h1; rw [hU] at h2
        linarith
      rw [hq0, payoff_eq, zero_smul, zero_add]
      exact D.xstar_mem_bestResponses_zero hD

end Admissible

end Data

/-! ### The closed loop -/

namespace Data

variable [NeZero n] (D : Data n)

/-- **Removal rate of the encoded parameters.** For the data of the game, the removal rate of
`Data.toParameters` is `σ`.

Source: derived here. -/
theorem toParameters_σ : D.toParameters.σ = D.σ := by
  simp only [toParameters, Parameters.σ]; ring

/-- **Rate of return to susceptibility of the encoded parameters.** For the data of the game, the
rate `ω` of `Data.toParameters` is `ω`.

Source: derived here. -/
theorem toParameters_ω : D.toParameters.ω = D.ω := by
  simp only [toParameters, Parameters.ω]; ring

/-- **The constant `η` of the encoded parameters.** For the data of the game, the constant `η` of
`Data.toParameters` is `η`.

Source: derived here. -/
theorem toParameters_η : D.toParameters.η = D.η := by
  rw [Parameters.η, toParameters_ω]; rfl

/-- **Lyapunov function of the closed loop.** For the data of the game and a storage function `S`
of pairs `(x, p)`, the function `L(I, R, x, q) = S(x, q β + r* - c) + 𝒮(I, R, β ⬝ᵥ x)` of states
`(I, R, x, q)`, where `𝒮` is the epidemic storage function `Parameters.epgStorage` of
`Data.toParameters`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 3.4, (14), written there in the
variables `(𝓑 I, 𝓑 R, x, q)`; the variables `(I, R, x, q)` are not used in the cited source. -/
noncomputable def lyapunov (S : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (y : ℝ × ℝ × (Fin n → ℝ) × ℝ) : ℝ :=
  S (y.2.2.1, D.payoff y.2.2.2) + D.toParameters.epgStorage y.1 y.2.1 (D.β ⬝ᵥ y.2.2.1)

/-- **The equilibrium set.** The states `(I, R, x, q)` with `I = I*`, `R = R*`, `x = x*` and
`q ∈ 𝔔*`: `𝔼* = {(I*, R*, x*)} × 𝔔*`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Theorem 1 (`𝔼* := (𝓘*, 𝓡*, x*) × 𝔔*`,
written there in the variables `(𝓑 I, 𝓑 R, x, q)`). -/
noncomputable def equilibriumSet : Set (ℝ × ℝ × (Fin n → ℝ) × ℝ) :=
  {y | y.1 = D.Istar ∧ y.2.1 = D.Rstar ∧ y.2.2.1 = D.xstar ∧ y.2.2.2 ∈ D.Qstar}

end Data

/-- **Solution of the closed loop of the SIRS epidemic population game with a dynamic payoff
mechanism.** For a revision protocol `T`, functions `I R q : ℝ → ℝ` and `x : ℝ → Fin n → ℝ`
satisfying on `[0, ∞)`, with one-sided derivatives at `0`,
`İ = (𝓑 (1 - I - R) - σ) I`, `Ṙ = γ I - ω R`, `q̇ = G(I, R, 𝓑)` and `ẋ = V(x, p)`, where
`𝓑 = β ⬝ᵥ x`, `G = (Î - I) + η (log I - log Î) + υ² (β* - 𝓑) + (𝓑 / γ) (R - R̂) (1 - η - R)` with
`Î = η (1 - σ / 𝓑)` and `R̂ = (1 - η) (1 - σ / 𝓑)`, `V` is the mean dynamic of `T`, and the payoff
is `p = q β + r* - c`; and `x(t)` stays in the simplex.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 1.1 (the model (EDM) and the
payoff (1)), Section 1.2 (the model (EPGa)–(EPGd)) and Section 3.2 (the functions `G` and `H` of
(9a)–(9b) and the stationary reward `r*`). Requiring `x(t)` to stay in the simplex, where the
protocol is defined, is not stated in the cited source. -/
structure IsSolution [NeZero n] (D : Data n) (T : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (I R q : ℝ → ℝ) (x : ℝ → Fin n → ℝ) : Prop where
  /-- `İ = (𝓑 (1 - I - R) - σ) I` with `𝓑 = β ⬝ᵥ x`. -/
  infected : ∀ t, 0 ≤ t →
    HasDerivWithinAt I ((D.β ⬝ᵥ x t * (1 - I t - R t) - D.σ) * I t) (Ici 0) t
  /-- `Ṙ = γ I - ω R`. -/
  recovered : ∀ t, 0 ≤ t → HasDerivWithinAt R (D.γ * I t - D.ω * R t) (Ici 0) t
  /-- `q̇ = G(I, R, 𝓑)`. -/
  planner : ∀ t, 0 ≤ t →
    HasDerivWithinAt q (D.toParameters.plannerRate (I t) (R t) (D.β ⬝ᵥ x t)) (Ici 0) t
  /-- `ẋ = V(x, p)` with the payoff `p = q β + r* - c`. -/
  population : ∀ t, 0 ≤ t → HasDerivWithinAt x (meanDynamic T (x t) (D.payoff (q t))) (Ici 0) t
  /-- The population state stays in the simplex. -/
  mem_simplex : ∀ t, 0 ≤ t → x t ∈ simplex (Fin n)

namespace Data

variable [NeZero n] (D : Data n)

/-- **Transmission rates of population states lie between the extreme levels.** For strictly
increasing levels `β` and a state `y` in the simplex, `β 0 ≤ β ⬝ᵥ y ≤ β ⊤`.

Source: derived here (the source's state space (15) records `β₁ ≤ 𝓑 ≤ βₙ`). -/
theorem dotProduct_mem_Icc (hβ : StrictMono D.β) {y : Fin n → ℝ} (hy : y ∈ simplex (Fin n)) :
    D.β 0 ≤ D.β ⬝ᵥ y ∧ D.β ⬝ᵥ y ≤ D.β ⊤ :=
  ⟨le_dotProduct_of_support hβ hy fun k _ => Fin.zero_le k,
    dotProduct_le_of_support hβ hy fun _ _ => le_top⟩

/-- **The epidemic storage function is nonnegative.** For the data of the game with `γ, ω > 0`,
and `I > 0`, `𝓑 > 0` and `σ < 𝓑`, the epidemic storage function of `Data.toParameters` satisfies
`𝒮(I, R, 𝓑) ≥ 0` for every `R`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 3.4, Remark 5 (`𝒮` is
nonnegative). -/
theorem epgStorage_nonneg {I R B : ℝ} (hγ : 0 < D.γ) (hω : 0 < D.ω) (hI : 0 < I)
    (hB : D.σ < B) (hB0 : 0 < B) : 0 ≤ D.toParameters.epgStorage I R B := by
  have hη : 0 < D.toParameters.η := by
    rw [toParameters_η, η]; exact div_pos hω (by linarith)
  have hBσ : D.toParameters.σ < B := by rw [toParameters_σ]; exact hB
  unfold Parameters.epgStorage
  have h1 := MathlibExt.Biology.Epidemiology.SEIRVital.volterra_nonneg
    (mul_pos hη (by linarith : 0 < B - D.toParameters.σ)) (mul_pos hB0 hI)
  have h2 : 0 ≤ 1 / (2 * D.toParameters.γ) * (B * R - (1 - D.toParameters.η) *
      (B - D.toParameters.σ)) ^ 2 := by
    have : 0 < D.toParameters.γ := hγ
    positivity
  have h3 : 0 ≤ D.toParameters.υ ^ 2 / 2 * (B - D.toParameters.βbar) ^ 2 := by positivity
  linarith

/-- **The equilibrium set is the zero set of the Lyapunov function.** Let the data of the game be
admissible, with `σ, γ, ω, υ > 0` and `σ < β 0`, let the revision protocol `T` be Nash stationary
and `δ`-passive with storage function `S` and dissipation function `P`. At every state
`(I, R, x, q)` with `I > 0` and `x` in the simplex, the Lyapunov function
`L = S(x, q β + r* - c) + 𝒮(I, R, β ⬝ᵥ x)` vanishes exactly when `(I, R, x, q) ∈ 𝔼*`, that is,
`I = I*`, `R = R*`, `x = x*` and `q ∈ 𝔔*`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 3.4 (the Lyapunov function (14),
Remark 5 and the zero set (16)) and Definition 6 (GASa), with Theorem 1 (`𝔼*` is GAS), stated there
on the state space (15) in the variables `(𝓑 I, 𝓑 R, x, q)`. The statement at every state with
`I > 0` is not stated in the cited source. -/
theorem lyapunov_eq_zero_iff (hD : D.IsAdmissible) (hσ : 0 < D.σ) (hγ : 0 < D.γ) (hω : 0 < D.ω)
    (hσβ : D.σ < D.β 0) (hυ : 0 < D.υ) {T : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {S P : (Fin n → ℝ) × (Fin n → ℝ) → ℝ} (hNS : IsNashStationary T) (hS : IsDeltaPassive T S P)
    {y : ℝ × ℝ × (Fin n → ℝ) × ℝ} (hI : 0 < y.1) (hx : y.2.2.1 ∈ simplex (Fin n)) :
    D.lyapunov S y = 0 ↔ y ∈ D.equilibriumSet := by
  obtain ⟨I, R, x, q⟩ := y
  simp only at hI hx
  have hB := D.dotProduct_mem_Icc hD.strictMono_β hx
  have hB0 : 0 < D.β ⬝ᵥ x := by linarith
  have hBσ : D.σ < D.β ⬝ᵥ x := by linarith
  have hη : 0 < D.η := div_pos hω (by linarith)
  have hS0 := hS.storage_nonneg x hx (D.payoff q)
  have hE0 := D.epgStorage_nonneg (R := R) hγ hω hI hBσ hB0
  have hbs := D.betaStar_mem_Ioo hD
  have hbs0 : 0 < D.betaStar := by linarith
  simp only [lyapunov, equilibriumSet, Set.mem_ofPred_eq]
  constructor
  · intro hL
    have hSz : S (x, D.payoff q) = 0 := by linarith
    have hEz : D.toParameters.epgStorage I R (D.β ⬝ᵥ x) = 0 := by linarith
    -- the three terms of the epidemic storage vanish
    unfold Parameters.epgStorage at hEz
    rw [toParameters_η, toParameters_σ] at hEz
    have ha : 0 < D.η * (D.β ⬝ᵥ x - D.σ) := mul_pos hη (by linarith)
    have hv := MathlibExt.Biology.Epidemiology.SEIRVital.volterra_nonneg ha (mul_pos hB0 hI)
    have hγ' : 0 < D.toParameters.γ := hγ
    have h2 : 0 ≤ 1 / (2 * D.toParameters.γ) * (D.β ⬝ᵥ x * R - (1 - D.η) *
        (D.β ⬝ᵥ x - D.σ)) ^ 2 := by positivity
    have h3 : 0 ≤ D.toParameters.υ ^ 2 / 2 * (D.β ⬝ᵥ x - D.toParameters.βbar) ^ 2 := by positivity
    have hvz : MathlibExt.Biology.Epidemiology.SEIRVital.volterra (D.η * (D.β ⬝ᵥ x - D.σ))
        (D.β ⬝ᵥ x * I) = 0 := by linarith
    have h2z : (D.β ⬝ᵥ x * R - (1 - D.η) * (D.β ⬝ᵥ x - D.σ)) ^ 2 = 0 := by
      have : 1 / (2 * D.toParameters.γ) * (D.β ⬝ᵥ x * R - (1 - D.η) *
          (D.β ⬝ᵥ x - D.σ)) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exfalso; have : 0 < 1 / (2 * D.toParameters.γ) := by positivity
        linarith
      · exact h
    have hBeq : D.β ⬝ᵥ x = D.betaStar := by
      have hυ0 : D.toParameters.υ ^ 2 / 2 * (D.β ⬝ᵥ x - D.toParameters.βbar) ^ 2 = 0 := by
        linarith
      have hυ' : D.toParameters.υ ^ 2 / 2 ≠ 0 := by
        have : 0 < D.toParameters.υ := hυ
        positivity
      have := (mul_eq_zero.1 hυ0).resolve_left hυ'
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      have hbb : D.toParameters.βbar = D.betaStar := rfl
      linarith
    have hIeq : D.β ⬝ᵥ x * I = D.η * (D.β ⬝ᵥ x - D.σ) :=
      (MathlibExt.Biology.Epidemiology.SEIRVital.volterra_eq_zero_iff ha (mul_pos hB0 hI)).1 hvz
    have hReq : D.β ⬝ᵥ x * R = (1 - D.η) * (D.β ⬝ᵥ x - D.σ) := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2z
      linarith
    have hV : meanDynamic T x (D.payoff q) = 0 := (hS.storage_eq_zero_iff x hx _).1 hSz
    have hBR : x ∈ bestResponses (D.payoff q) := (hNS x hx _).1 hV
    obtain ⟨hxs, hq⟩ := (D.mem_bestResponses_payoff_iff hD).1 ⟨hBR, hBeq⟩
    rw [hBeq] at hIeq hReq
    refine ⟨?_, ?_, hxs, hq⟩
    · rw [Istar]; field_simp; linarith
    · rw [Rstar]; field_simp; linarith
  · rintro ⟨rfl, rfl, rfl, hq⟩
    have hBR := (D.mem_bestResponses_payoff_iff hD (q := q) (y := D.xstar)).2 ⟨rfl, hq⟩
    have hV : meanDynamic T D.xstar (D.payoff q) = 0 := (hNS _ hx _).2 hBR.1
    have hSz : S (D.xstar, D.payoff q) = 0 := (hS.storage_eq_zero_iff _ hx _).2 hV
    rw [hSz, zero_add]
    have hb : D.β ⬝ᵥ D.xstar = D.betaStar := rfl
    unfold Parameters.epgStorage
    rw [toParameters_η, toParameters_σ, hb]
    have hbb : D.toParameters.βbar = D.betaStar := rfl
    have hI' : D.betaStar * D.Istar = D.η * (D.betaStar - D.σ) := by
      rw [Istar]; field_simp
    have hR' : D.betaStar * D.Rstar = (1 - D.η) * (D.betaStar - D.σ) := by
      rw [Rstar]; field_simp
    rw [hI', hR', hbb, MathlibExt.Biology.Epidemiology.SEIRVital.volterra]
    have ha : D.η * (D.betaStar - D.σ) ≠ 0 := (mul_pos hη (by linarith)).ne'
    rw [div_self ha, Real.log_one]
    ring

/-- **Global asymptotic stability in the sense of the source's Definition 6.** For a revision
protocol `T` and the Lyapunov function `L = D.lyapunov S` of a storage function `S`, a set `E` of
states `(I, R, x, q)` such that

* (GASa) at every state with `I > 0` and `x` in the simplex, `L` vanishes exactly on `E`;
* (GASb) every solution of the closed loop with `I(0) > 0` has a cluster point in `E` as `t → ∞`;
* (GASc) every cluster point as `t → ∞` of such a solution lies in `E`.

Unlike the standard notion of global asymptotic stability, it has no Lyapunov-stability clause.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Definition 6, stated there for the state
space (15) in the variables `(𝓑 I, 𝓑 R, x, q)` and for the accumulation points of `{𝒴(t) | t ≥ 0}`.
Reading these as the cluster points of `𝒴(t)` as `t → ∞`, and using the variables `(I, R, x, q)` on
all states with `I > 0`, is not stated in the cited source. -/
def IsAttractingZeroSet (T : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (S : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (E : Set (ℝ × ℝ × (Fin n → ℝ) × ℝ)) : Prop :=
  (∀ y : ℝ × ℝ × (Fin n → ℝ) × ℝ, 0 < y.1 → y.2.2.1 ∈ simplex (Fin n) →
    (y ∈ E ↔ D.lyapunov S y = 0)) ∧
  ∀ (I R q : ℝ → ℝ) (x : ℝ → Fin n → ℝ), IsSolution D T I R q x → 0 < I 0 →
    (∃ y ∈ E, MapClusterPt y atTop fun t => (I t, R t, x t, q t)) ∧
      ∀ y, MapClusterPt y atTop (fun t => (I t, R t, x t, q t)) → y ∈ E

end Data

end Domains.Biology.Epidemiology.EpidemicPopulationGameEDM
