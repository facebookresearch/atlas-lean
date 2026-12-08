/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.ForwardFlow
public import MathlibExt.Probability.Independence.FubiniExtension
public import MathlibExt.Combinatorics.FinitelyForcibleGraphons
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Algebra.Monoid

/-!
# Finite-state graphon games for epidemic control

A continuum of players `x ∈ [0, 1]` moves on a finite state space `E`. Player `x` in state `e`
picks a control `a` from a set `A ⊆ ℝ` and jumps to `e'` at rate `q^x_{e,e'}(a, z)`, where `z` is
the player's **neighbourhood aggregate**
`Z^x_t = ∫₀¹ w(x, y) ∑_e K(φ^y(t, e), e) p^y(t, e) dy`
for a graphon `w`, an impact function `K`, feedback strategies `φ^y` and state distributions
`p^y(t, ·)` (Aurell–Carmona–Dayanıklı–Laurière 2021, §2). Each player minimizes the expected
running cost `f^x` plus the terminal cost `g^x` given the aggregate flow.

For a feedback strategy `σ(t, e)` (continuous in time in each state, with values in `A`), the
state distribution of a player is the forward Kolmogorov flow of the controlled rate matrix
`Q^x(σ(t, ·), Z_t)`, and the expected cost is the deterministic functional
`∫_s^T ∑_e p(t, e) f^x(t, e, Z_t, σ(t, e)) dt + ∑_e p(T, e) g^x(e, Z_T)`.

## Main definitions

* `Model E`: the data `(T, A, w, q, K, f, g, p₀)` of a finite-state graphon game.
* `Model.aggregate`, `Model.hamiltonian`, `Model.minHamiltonian`, `diffOp` (the operator
  `Δ_e`), `Model.IsHamiltonianMinimizer`, `Model.IsAdmissible`, `Model.controlledRates`,
  `Model.IsStateFlow`, `Model.cost`, `Model.IsHJBSolution`, `feedback`.
* `Model.IsNashEquilibrium`: no player gains from a unilateral deviation (source Definition 2.5).
* `Model.IsForwardBackwardSolution`: the coupled HJB–Kolmogorov system (source (2.13)).

## Main results

* `Model.dotProduct_le_cost`, `Model.cost_feedback_eq`, `Model.isLeast_cost`: the **verification
  theorem** (source Theorem 2.6): for bounded rate matrices, a Hamiltonian minimizer `â`, a
  continuous aggregate and a continuous running cost, a solution `u` of the HJB equation,
  continuous on `[0, T]` and differentiable on `(0, T)`, bounds the cost of every admissible
  strategy from below, and an admissible Hamiltonian feedback `φ̂(t, e) = â_e(t, Z_t, u(t, ·))`
  attains the bound; with jump rates continuous in `(a, z)`, `u` is the value function and
  `φ̂` is an optimal Markov control.
* `Model.isNashEquilibrium_of_isForwardBackwardSolution`: for bounded rate matrices, a continuous
  running cost, nonnegative initial distributions and `T ≥ 0`, a solution of the forward–backward
  system for a Hamiltonian minimizer `â`, with continuous aggregates and admissible feedback, is a
  Nash equilibrium.
* `Model.ae_integral_impact_eq`: the **law of large numbers** for the aggregate (source
  Theorem 4.5 (ii)): on a Fubini extension, the random aggregate of essentially pairwise
  independent states equals its deterministic counterpart almost surely;
  `Model.integral_impact_eq_sum` writes the expected impact through the state law, and
  `Model.continuousOn_aggregate` shows that, for a graphon and a bounded impact continuous in the
  control, the aggregate of time-continuous strategies and bounded state laws, measurable in the
  player, is continuous in time (source Theorem 4.5 (iii)).

The construction of the controlled jump processes on a rich Fubini extension (source Theorem 4.2,
Proposition 4.4 and Theorem 4.5 (i)) is not formalized here: the law of large numbers is proved
for any essentially pairwise independent family of states.

The existence theorem for the forward–backward system (source Theorem 2.8) is proved in
`Domains.Biology.Epidemiology.FiniteStateGraphonGameExistsLipschitzHamiltonianMinimizer`.

## References

* A. Aurell, R. Carmona, G. Dayanıklı, M. Laurière, *Finite State Graphon Games with Applications
  to Epidemics*, arXiv:2106.07859 (2021); Dyn. Games Appl. 12 (2022), 49–81.
-/

@[expose] public section

open MeasureTheory Set Finset Matrix ProbabilityTheory
open MathlibExt.Combinatorics.FinitelyForcibleOptimumOWR4212Problem011Wanted (IsGraphon)

namespace Domains.Biology.Epidemiology.FiniteStateGraphonGame

/-- **Finite-state graphon game.** The data of the game: the horizon `T`, the control set `A`,
the graphon `w`, the jump rates `q x e e' a z` of player `x` from `e` to `e'` under control `a`
and aggregate `z`, the impact function `K a e`, the running cost `f x t e z a`, the terminal
cost `g x e z` and the initial state distributions `p₀ x`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, §2.1–2.2. -/
structure Model (E : Type*) where
  /-- The time horizon `T`. -/
  T : ℝ
  /-- The control set `A`. -/
  A : Set ℝ
  /-- The graphon `w(x, y)`. -/
  w : ℝ → ℝ → ℝ
  /-- The jump rate `q^x_{e,e'}(a, z)`. -/
  q : ℝ → E → E → ℝ → ℝ → ℝ
  /-- The impact function `K(a, e)`. -/
  K : ℝ → E → ℝ
  /-- The running cost `f^x(t, e, z, a)`. -/
  f : ℝ → ℝ → E → ℝ → ℝ → ℝ
  /-- The terminal cost `g^x(e, z)`. -/
  g : ℝ → E → ℝ → ℝ
  /-- The initial state distribution `p^x_0(e)`. -/
  p₀ : ℝ → E → ℝ

/-- **The difference operator `Δ_e`.** `(Δ_e h)(e') = h(e') - h(e)`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, §2.1. -/
def diffOp {E : Type*} (e : E) (h : E → ℝ) : E → ℝ := fun e' => h e' - h e

/-- **Hamiltonian feedback.** `φ̂^x(t, e) = â^x_e(t, Z_t, u(t, ·))`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, Theorem 2.6. -/
def feedback {E : Type*} (â : ℝ → ℝ → E → ℝ → (E → ℝ) → ℝ) (x : ℝ) (Z : ℝ → ℝ)
    (u : ℝ → E → ℝ) : ℝ → E → ℝ :=
  fun t e => â x t e (Z t) (u t)

variable {E : Type*} [Fintype E]

namespace Model

variable (M : Model E)

/-- **Rate matrix of a player.** `Q^x(a, z) = [q^x_{e,e'}(a, z)]_{e,e'}`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, §2.1. -/
def rateMatrix (x a z : ℝ) : Matrix E E ℝ := Matrix.of fun e e' => M.q x e e' a z

/-- **Neighbourhood aggregate.** For feedback strategies `φ y t e` and state distributions
`p y t e`, player `x` perceives at time `t` the graphon average
`Z^x_t = ∫₀¹ w(x, y) ∑_e K(φ^y(t, e), e) p^y(t, e) dy`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, (2.13), third line. -/
noncomputable def aggregate (φ p : ℝ → ℝ → E → ℝ) (x t : ℝ) : ℝ :=
  ∫ y in Icc (0 : ℝ) 1, M.w x y * ∑ e, M.K (φ y t e) e * p y t e

/-- **Hamiltonian.** `H^x(t, e, z, h, a) = 1_e Q^x(a, z) h + f^x(t, e, z, a)`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, (2.8). -/
def hamiltonian (x t : ℝ) (e : E) (z : ℝ) (h : E → ℝ) (a : ℝ) : ℝ :=
  (M.rateMatrix x a z *ᵥ h) e + M.f x t e z a

/-- **Hamiltonian minimizer.** `â x t e z h` lies in `A` and minimizes `a ↦ H^x(t, e, z, h, a)`
over `A`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, §2.3, before (2.9). -/
def IsHamiltonianMinimizer (â : ℝ → ℝ → E → ℝ → (E → ℝ) → ℝ) : Prop :=
  ∀ x t e z h, â x t e z h ∈ M.A ∧
    ∀ a ∈ M.A, M.hamiltonian x t e z h (â x t e z h) ≤ M.hamiltonian x t e z h a

/-- **Minimized Hamiltonian.** `Ĥ^x(t, e, z, h) = H^x(t, e, z, h, â^x_e(t, z, h))`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, (2.9). -/
def minHamiltonian (â : ℝ → ℝ → E → ℝ → (E → ℝ) → ℝ) (x t : ℝ) (e : E) (z : ℝ)
    (h : E → ℝ) : ℝ :=
  M.hamiltonian x t e z h (â x t e z h)

/-- **Admissible strategy.** A feedback strategy `σ t e` on `[s, T]` with values in `A` that is
continuous in time in every state.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, §2.2 and §4.1.3. -/
def IsAdmissible (s : ℝ) (σ : ℝ → E → ℝ) : Prop :=
  (∀ t ∈ Icc s M.T, ∀ e, σ t e ∈ M.A) ∧ ∀ e, ContinuousOn (fun t => σ t e) (Icc s M.T)

/-- **Controlled rate matrix.** Under the feedback `σ` and the aggregate flow `Z`, the row of
state `e` at time `t` is that of `Q^x(σ(t, e), Z_t)`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, (2.13), first line. -/
def controlledRates (x : ℝ) (σ : ℝ → E → ℝ) (Z : ℝ → ℝ) (t : ℝ) : Matrix E E ℝ :=
  Matrix.of fun e e' => M.q x e e' (σ t e) (Z t)

/-- **State distribution flow.** `p` solves the Kolmogorov forward equation
`ṗ(t, e) = ∑_{e'} q^x_{e',e}(σ(t, e'), Z_t) p(t, e')` on `[s, T]`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, (2.5) and (2.13). -/
def IsStateFlow (x : ℝ) (σ : ℝ → E → ℝ) (Z : ℝ → ℝ) (s : ℝ) (p : ℝ → E → ℝ) : Prop :=
  IsForwardFlow (M.controlledRates x σ Z) s M.T p

/-- **Expected cost from time `s`.** For the state distribution flow `p` of the feedback `σ`,
`∫_s^T ∑_e p(t, e) f^x(t, e, Z_t, σ(t, e)) dt + ∑_e p(T, e) g^x(e, Z_T)`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, (2.7). -/
noncomputable def cost (x : ℝ) (σ : ℝ → E → ℝ) (Z : ℝ → ℝ) (s : ℝ) (p : ℝ → E → ℝ) : ℝ :=
  (∫ t in s..M.T, ∑ e, p t e * M.f x t e (Z t) (σ t e)) + ∑ e, p M.T e * M.g x e (Z M.T)

/-- **HJB solution.** `u` is continuous on `[0, T]`, solves
`u̇(t, e) = -Ĥ^x(t, e, Z_t, Δ_e u(t, ·))` on `(0, T)` and `u(T, e) = g^x(e, Z_T)`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, (2.11). -/
def IsHJBSolution (â : ℝ → ℝ → E → ℝ → (E → ℝ) → ℝ) (x : ℝ) (Z : ℝ → ℝ)
    (u : ℝ → E → ℝ) : Prop :=
  ContinuousOn u (Icc 0 M.T) ∧
    (∀ t ∈ Ioo 0 M.T,
      HasDerivAt u (fun e => -M.minHamiltonian â x t e (Z t) (diffOp e (u t))) t) ∧
    ∀ e, u M.T e = M.g x e (Z M.T)

/-- **Nash equilibrium.** Every player `x ∈ [0, 1]` plays an admissible strategy `φ x` with state
distribution flow `p x` started at `p₀ x` against the aggregate `Z^x` generated by `(φ, p)`, and
no admissible deviation `σ` lowers the cost of player `x` against that aggregate.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, Definition 2.5. -/
def IsNashEquilibrium (φ p : ℝ → ℝ → E → ℝ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1, M.IsAdmissible 0 (φ x) ∧
    M.IsStateFlow x (φ x) (M.aggregate φ p x) 0 (p x) ∧ p x 0 = M.p₀ x ∧
    ∀ (σ : ℝ → E → ℝ) (r : ℝ → E → ℝ), M.IsAdmissible 0 σ →
      M.IsStateFlow x σ (M.aggregate φ p x) 0 r → r 0 = M.p₀ x →
        M.cost x (φ x) (M.aggregate φ p x) 0 (p x) ≤ M.cost x σ (M.aggregate φ p x) 0 r

/-- **Forward–backward system at equilibrium.** For every player `x ∈ [0, 1]`, `u x` solves the
HJB equation against the aggregate `Z x`, `p x` is the state distribution flow of the feedback
`φ̂^x` started at `p₀ x`, and `Z x t` is the aggregate generated by `(φ̂, p)` for `t ∈ [0, T]`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, (2.13). -/
def IsForwardBackwardSolution (â : ℝ → ℝ → E → ℝ → (E → ℝ) → ℝ) (u p : ℝ → ℝ → E → ℝ)
    (Z : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1, M.IsHJBSolution â x (Z x) (u x) ∧
    M.IsStateFlow x (feedback â x (Z x) (u x)) (Z x) 0 (p x) ∧ p x 0 = M.p₀ x ∧
    ∀ t ∈ Icc 0 M.T, Z x t = M.aggregate (fun y => feedback â y (Z y) (u y)) p x t

variable {M}

/-- **The Hamiltonian only sees differences.** If `Q^x(a, z)` is a rate matrix, then
`H^x(t, e, z, Δ_e h, a) = H^x(t, e, z, h, a)`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, before (2.11). -/
theorem hamiltonian_diffOp {x t z a : ℝ} (hQ : IsRateMatrix (M.rateMatrix x a z)) (e : E)
    (h : E → ℝ) : M.hamiltonian x t e z (diffOp e h) a = M.hamiltonian x t e z h a := by
  have hs := hQ.sum_row e
  simp only [hamiltonian, diffOp, mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hs, zero_mul, sub_zero]

/-- **The minimized Hamiltonian is a lower bound.** If `Q^x(a, z)` is a rate matrix for every
`a ∈ A`, then `Ĥ^x(t, e, z, Δ_e h) ≤ H^x(t, e, z, h, a)` for every `a ∈ A`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, (2.9). -/
theorem minHamiltonian_diffOp_le {â : ℝ → ℝ → E → ℝ → (E → ℝ) → ℝ}
    (hâ : M.IsHamiltonianMinimizer â) {x t z : ℝ}
    (hQ : ∀ a ∈ M.A, IsRateMatrix (M.rateMatrix x a z)) (e : E) (h : E → ℝ) {a : ℝ}
    (ha : a ∈ M.A) : M.minHamiltonian â x t e z (diffOp e h) ≤ M.hamiltonian x t e z h a := by
  rw [minHamiltonian, ← hamiltonian_diffOp (hQ a ha) e h]
  exact (hâ x t e z (diffOp e h)).2 a ha

/-- **The minimizer at `h` attains the minimized Hamiltonian at `Δ_e h`.** If `Q^x(a, z)` is a
rate matrix for every `a ∈ A`, then `Ĥ^x(t, e, z, Δ_e h) = H^x(t, e, z, h, â^x_e(t, z, h))`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, (2.9) and (2.11). -/
theorem minHamiltonian_diffOp_eq {â : ℝ → ℝ → E → ℝ → (E → ℝ) → ℝ}
    (hâ : M.IsHamiltonianMinimizer â) {x t z : ℝ}
    (hQ : ∀ a ∈ M.A, IsRateMatrix (M.rateMatrix x a z)) (e : E) (h : E → ℝ) :
    M.minHamiltonian â x t e z (diffOp e h) = M.hamiltonian x t e z h (â x t e z h) := by
  refine le_antisymm (minHamiltonian_diffOp_le hâ hQ e h (hâ x t e z h).1) ?_
  have hmem := (hâ x t e z (diffOp e h)).1
  calc M.hamiltonian x t e z h (â x t e z h)
      ≤ M.hamiltonian x t e z h (â x t e z (diffOp e h)) := (hâ x t e z h).2 _ hmem
    _ = M.minHamiltonian â x t e z (diffOp e h) := by
        rw [minHamiltonian, hamiltonian_diffOp (hQ _ hmem)]

/-- **Flows depend on the aggregate only on `[s, T]`.** If `Z = Z'` on `[s, T]`, then `p` is a
state distribution flow for `Z` exactly when it is one for `Z'`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, (2.5). -/
theorem isStateFlow_congr {x s : ℝ} {σ : ℝ → E → ℝ} {Z Z' : ℝ → ℝ} {p : ℝ → E → ℝ}
    (hZ : EqOn Z Z' (Icc s M.T)) : M.IsStateFlow x σ Z s p ↔ M.IsStateFlow x σ Z' s p := by
  have key : ∀ t ∈ Ioo s M.T, M.controlledRates x σ Z t = M.controlledRates x σ Z' t :=
    fun t ht => by simp only [controlledRates, hZ (Ioo_subset_Icc_self ht)]
  constructor
  · exact fun h => ⟨h.1, fun t ht => by rw [← key t ht]; exact h.2 t ht⟩
  · exact fun h => ⟨h.1, fun t ht => by rw [key t ht]; exact h.2 t ht⟩

/-- **Costs depend on the aggregate only on `[s, T]`.** If `s ≤ T` and `Z = Z'` on `[s, T]`,
then the two expected costs agree.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, (2.7). -/
theorem cost_congr {x s : ℝ} (hs : s ≤ M.T) {σ : ℝ → E → ℝ} {Z Z' : ℝ → ℝ} {p : ℝ → E → ℝ}
    (hZ : EqOn Z Z' (Icc s M.T)) : M.cost x σ Z s p = M.cost x σ Z' s p := by
  unfold cost
  rw [hZ (right_mem_Icc.2 hs)]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hs] at ht
  simp only [hZ ht]

/-- Rates of an admissible strategy: off-diagonal nonnegativity, row sums and bounds. -/
private theorem controlledRates_props
    (hrate : ∀ x a z, a ∈ M.A → IsRateMatrix (M.rateMatrix x a z)) {qmax : ℝ}
    (hbdd : ∀ x e e' a z, a ∈ M.A → |M.q x e e' a z| ≤ qmax) {x s : ℝ} {σ : ℝ → E → ℝ}
    (hσ : ∀ t ∈ Icc s M.T, ∀ e, σ t e ∈ M.A) (Z : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc s M.T) :
    (∀ i j, i ≠ j → 0 ≤ M.controlledRates x σ Z t i j) ∧
      (∀ i, ∑ j, M.controlledRates x σ Z t i j = 0) ∧
      ∀ i j, |M.controlledRates x σ Z t i j| ≤ qmax := by
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j => hbdd x i j _ _ (hσ t ht i)⟩
  · exact (hrate x _ (Z t) (hσ t ht i)).nonneg_of_ne hij
  · exact (hrate x _ (Z t) (hσ t ht i)).sum_row i

/-- The derivative of `p(t) ⬝ u(t)` along a flow and an HJB solution, written per state. -/
private theorem hasDerivAt_dotProduct_hjb {â : ℝ → ℝ → E → ℝ → (E → ℝ) → ℝ} {x : ℝ}
    {Z : ℝ → ℝ} {u : ℝ → E → ℝ} (hu : M.IsHJBSolution â x Z u) {s : ℝ} (hs : 0 ≤ s)
    {σ : ℝ → E → ℝ} {p : ℝ → E → ℝ} (hp : M.IsStateFlow x σ Z s p) {t : ℝ}
    (ht : t ∈ Ioo s M.T) :
    HasDerivAt (fun r => p r ⬝ᵥ u r) (∑ e, p t e * (M.hamiltonian x t e (Z t) (u t) (σ t e) -
      M.f x t e (Z t) (σ t e) - M.minHamiltonian â x t e (Z t) (diffOp e (u t)))) t := by
  have h := hp.hasDerivAt_dotProduct ht (hu.2.1 t ⟨hs.trans_lt ht.1, ht.2⟩)
  convert h using 1
  simp only [dotProduct, hamiltonian, controlledRates, rateMatrix, mulVec, Pi.add_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Matrix.of_apply]
  ring

/-- **Verification theorem, lower bound.** Let every `Q^x(a, z)`, `a ∈ A`, be a rate matrix with
entries bounded by `qmax`, let `â` minimize the Hamiltonian, let `u` solve the HJB equation
against a continuous aggregate `Z`, and let `f^x` be continuous. Then for every `s ∈ [0, T]`,
every admissible `σ` on `[s, T]` and every state distribution flow `p` of `σ` with `p(s) ≥ 0`,
`p(s) ⬝ u(s) ≤ cost(σ)`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, Theorem 2.6 and its proof
in Appendix A.1. -/
theorem dotProduct_le_cost (hrate : ∀ x a z, a ∈ M.A → IsRateMatrix (M.rateMatrix x a z))
    {qmax : ℝ} (hbdd : ∀ x e e' a z, a ∈ M.A → |M.q x e e' a z| ≤ qmax)
    {â : ℝ → ℝ → E → ℝ → (E → ℝ) → ℝ} (hâ : M.IsHamiltonianMinimizer â) {x : ℝ}
    (hf : ∀ e, Continuous fun r : ℝ × ℝ × ℝ => M.f x r.1 e r.2.1 r.2.2) {Z : ℝ → ℝ}
    (hZ : ContinuousOn Z (Icc 0 M.T)) {u : ℝ → E → ℝ} (hu : M.IsHJBSolution â x Z u) {s : ℝ}
    (hs : s ∈ Icc 0 M.T) {σ : ℝ → E → ℝ} (hσ : M.IsAdmissible s σ) {p : ℝ → E → ℝ}
    (hp : M.IsStateFlow x σ Z s p) (hp0 : ∀ e, 0 ≤ p s e) :
    p s ⬝ᵥ u s ≤ M.cost x σ Z s p := by
  have hsub : Icc s M.T ⊆ Icc 0 M.T := Icc_subset_Icc hs.1 le_rfl
  have hprops := fun t (ht : t ∈ Icc s M.T) => controlledRates_props hrate hbdd (x := x) hσ.1 Z ht
  have hpos : ∀ t ∈ Icc s M.T, ∀ e, 0 ≤ p t e :=
    hp.nonneg (fun t ht => (hprops t (Ioo_subset_Icc_self ht)).1)
      (fun t ht => (hprops t (Ioo_subset_Icc_self ht)).2.2) hp0
  set L : ℝ → ℝ := fun t => ∑ e, p t e * M.f x t e (Z t) (σ t e) with hL
  have hLc : ContinuousOn L (Icc s M.T) :=
    continuousOn_finsetSum _ fun e _ => (hp.continuousOn_apply e).mul
      ((hf e).comp_continuousOn (continuousOn_id.prodMk
        ((hZ.mono hsub).prodMk (hσ.2 e))))
  have hgc : ContinuousOn (fun r => -(p r ⬝ᵥ u r)) (Icc s M.T) :=
    (continuousOn_finsetSum _ fun e _ => (hp.continuousOn_apply e).mul
      ((continuous_apply e).comp_continuousOn (hu.1.mono hsub))).neg
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hs.2 hgc
    (fun t ht => (hasDerivAt_dotProduct_hjb hu hs.1 hp ht).neg.hasDerivWithinAt)
    (hLc.integrableOn_Icc) (fun t ht => by
      have hle : ∀ e, 0 ≤ p t e * (M.hamiltonian x t e (Z t) (u t) (σ t e) -
          M.minHamiltonian â x t e (Z t) (diffOp e (u t))) := fun e =>
        mul_nonneg (hpos t (Ioo_subset_Icc_self ht) e) (sub_nonneg.2
          (minHamiltonian_diffOp_le hâ (fun a ha => hrate x a (Z t) ha) e (u t)
            (hσ.1 t (Ioo_subset_Icc_self ht) e)))
      have : 0 ≤ ∑ e, p t e * (M.hamiltonian x t e (Z t) (u t) (σ t e) -
          M.minHamiltonian â x t e (Z t) (diffOp e (u t))) := Finset.sum_nonneg fun e _ => hle e
      simp only [hL, ← Finset.sum_neg_distrib]
      rw [← sub_nonneg, ← Finset.sum_sub_distrib]
      convert this using 2 with e
      ring)
  have hT : p M.T ⬝ᵥ u M.T = ∑ e, p M.T e * M.g x e (Z M.T) := by
    simp only [dotProduct, hu.2.2]
  simp only [cost]
  linarith

/-- **Verification theorem, optimal feedback.** Under the rate-matrix hypothesis, if `â`
minimizes the Hamiltonian, `u` solves the HJB equation against a continuous aggregate `Z`,
`f^x` is continuous and the feedback `φ̂^x(t, e) = â^x_e(t, Z_t, u(t, ·))` is admissible on
`[s, T]`, then every state distribution flow `p` of `φ̂^x` has `cost(φ̂^x) = p(s) ⬝ u(s)`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, Theorem 2.6 and its proof
in Appendix A.1. -/
theorem cost_feedback_eq (hrate : ∀ x a z, a ∈ M.A → IsRateMatrix (M.rateMatrix x a z))
    {qmax : ℝ} (hbdd : ∀ x e e' a z, a ∈ M.A → |M.q x e e' a z| ≤ qmax)
    {â : ℝ → ℝ → E → ℝ → (E → ℝ) → ℝ} (hâ : M.IsHamiltonianMinimizer â) {x : ℝ}
    (hf : ∀ e, Continuous fun r : ℝ × ℝ × ℝ => M.f x r.1 e r.2.1 r.2.2) {Z : ℝ → ℝ}
    (hZ : ContinuousOn Z (Icc 0 M.T)) {u : ℝ → E → ℝ} (hu : M.IsHJBSolution â x Z u) {s : ℝ}
    (hs : s ∈ Icc 0 M.T) (hφ : M.IsAdmissible s (feedback â x Z u)) {p : ℝ → E → ℝ}
    (hp : M.IsStateFlow x (feedback â x Z u) Z s p) (hp0 : ∀ e, 0 ≤ p s e) :
    M.cost x (feedback â x Z u) Z s p = p s ⬝ᵥ u s := by
  refine le_antisymm ?_ (dotProduct_le_cost hrate hbdd hâ hf hZ hu hs hφ hp hp0)
  have hsub : Icc s M.T ⊆ Icc 0 M.T := Icc_subset_Icc hs.1 le_rfl
  set σ := feedback â x Z u
  set L : ℝ → ℝ := fun t => ∑ e, p t e * M.f x t e (Z t) (σ t e) with hL
  have hLc : ContinuousOn L (Icc s M.T) :=
    continuousOn_finsetSum _ fun e _ => (hp.continuousOn_apply e).mul
      ((hf e).comp_continuousOn (continuousOn_id.prodMk
        ((hZ.mono hsub).prodMk (hφ.2 e))))
  have hgc : ContinuousOn (fun r => p r ⬝ᵥ u r) (Icc s M.T) :=
    continuousOn_finsetSum _ fun e _ => (hp.continuousOn_apply e).mul
      ((continuous_apply e).comp_continuousOn (hu.1.mono hsub))
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hs.2 hgc
    (fun t ht => (hasDerivAt_dotProduct_hjb hu hs.1 hp ht).hasDerivWithinAt)
    (hLc.neg.integrableOn_Icc) (fun t ht => by
      have heq : ∀ e, M.hamiltonian x t e (Z t) (u t) (σ t e) =
          M.minHamiltonian â x t e (Z t) (diffOp e (u t)) := fun e =>
        (minHamiltonian_diffOp_eq hâ (fun a ha => hrate x a (Z t) ha) e (u t)).symm
      simp only [hL, heq, Pi.neg_apply, ← Finset.sum_neg_distrib]
      exact le_of_eq (Finset.sum_congr rfl fun e _ => by ring))
  have hT : p M.T ⬝ᵥ u M.T = ∑ e, p M.T e * M.g x e (Z M.T) := by
    simp only [dotProduct, hu.2.2]
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at key
  simp only [cost]
  linarith

/-- **The HJB solution is the value function.** Under the hypotheses of `cost_feedback_eq`, with
continuous jump rates `q^x_{e,e'}` and an admissible Hamiltonian feedback on `[s, T]`, the value
`u(s, e)` is the least expected cost from time `s` in state `e` over all admissible strategies on
`[s, T]` and their state distribution flows started at the point mass at `e`; the feedback
attains it.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, Theorem 2.6. -/
theorem isLeast_cost [DecidableEq E]
    (hrate : ∀ x a z, a ∈ M.A → IsRateMatrix (M.rateMatrix x a z))
    {qmax : ℝ} (hbdd : ∀ x e e' a z, a ∈ M.A → |M.q x e e' a z| ≤ qmax)
    {â : ℝ → ℝ → E → ℝ → (E → ℝ) → ℝ} (hâ : M.IsHamiltonianMinimizer â) {x : ℝ}
    (hq : ∀ e e', Continuous fun r : ℝ × ℝ => M.q x e e' r.1 r.2)
    (hf : ∀ e, Continuous fun r : ℝ × ℝ × ℝ => M.f x r.1 e r.2.1 r.2.2) {Z : ℝ → ℝ}
    (hZ : ContinuousOn Z (Icc 0 M.T)) {u : ℝ → E → ℝ} (hu : M.IsHJBSolution â x Z u) {s : ℝ}
    (hs : s ∈ Icc 0 M.T) (hφ : M.IsAdmissible s (feedback â x Z u)) (e₀ : E) :
    IsLeast {c | ∃ σ r, M.IsAdmissible s σ ∧ M.IsStateFlow x σ Z s r ∧ r s = Pi.single e₀ 1 ∧
      c = M.cost x σ Z s r} (u s e₀) := by
  have hdot : ∀ r : ℝ → E → ℝ, r s = Pi.single e₀ 1 → r s ⬝ᵥ u s = u s e₀ := fun r hr => by
    rw [hr, single_one_dotProduct]
  have hnn : ∀ r : ℝ → E → ℝ, r s = Pi.single e₀ 1 → ∀ e, 0 ≤ r s e := fun r hr e => by
    rw [hr]
    by_cases h : e = e₀
    · subst h; simp
    · simp [h]
  have hsub : Icc s M.T ⊆ Icc 0 M.T := Icc_subset_Icc hs.1 le_rfl
  have hQc : ContinuousOn (M.controlledRates x (feedback â x Z u) Z) (Icc s M.T) :=
    continuousOn_pi.2 fun e => continuousOn_pi.2 fun e' =>
      (hq e e').comp_continuousOn ((hφ.2 e).prodMk (hZ.mono hsub))
  obtain ⟨r, hr, hr0⟩ := exists_isForwardFlow hs.2 hQc (Pi.single e₀ 1)
  refine ⟨⟨feedback â x Z u, r, hφ, hr, hr0, ?_⟩, ?_⟩
  · rw [cost_feedback_eq hrate hbdd hâ hf hZ hu hs hφ hr (hnn r hr0), hdot r hr0]
  · rintro c ⟨σ, r', hσ, hr', hr0', rfl⟩
    rw [← hdot r' hr0']
    exact dotProduct_le_cost hrate hbdd hâ hf hZ hu hs hσ hr' (hnn r' hr0')

/-- **Forward–backward solutions are Nash equilibria.** Under the rate-matrix and boundedness
hypotheses, with continuous running costs, nonnegative initial distributions and `T ≥ 0`, if `â`
minimizes the Hamiltonian, `(u, p, Z)` solves the forward–backward system, every `Z x` is
continuous on `[0, T]` and every feedback `φ̂^x` is admissible on `[0, T]`, then the profile `φ̂`
with flows `p` is a Nash equilibrium.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, §2.3 (characterization
before Theorem 2.6, and Theorems 2.6 and 2.8). -/
theorem isNashEquilibrium_of_isForwardBackwardSolution
    (hrate : ∀ x a z, a ∈ M.A → IsRateMatrix (M.rateMatrix x a z))
    {qmax : ℝ} (hbdd : ∀ x e e' a z, a ∈ M.A → |M.q x e e' a z| ≤ qmax)
    {â : ℝ → ℝ → E → ℝ → (E → ℝ) → ℝ} (hâ : M.IsHamiltonianMinimizer â)
    (hf : ∀ x e, Continuous fun r : ℝ × ℝ × ℝ => M.f x r.1 e r.2.1 r.2.2) (hT : 0 ≤ M.T)
    (hinit : ∀ x ∈ Icc (0 : ℝ) 1, ∀ e, 0 ≤ M.p₀ x e) {u p : ℝ → ℝ → E → ℝ} {Z : ℝ → ℝ → ℝ}
    (hsol : M.IsForwardBackwardSolution â u p Z)
    (hZ : ∀ x ∈ Icc (0 : ℝ) 1, ContinuousOn (Z x) (Icc 0 M.T))
    (hφ : ∀ x ∈ Icc (0 : ℝ) 1, M.IsAdmissible 0 (feedback â x (Z x) (u x))) :
    M.IsNashEquilibrium (fun y => feedback â y (Z y) (u y)) p := by
  intro x hx
  obtain ⟨hu, hp, hp0, hagg⟩ := hsol x hx
  have hEq : EqOn (M.aggregate (fun y => feedback â y (Z y) (u y)) p x) (Z x) (Icc 0 M.T) :=
    fun t ht => (hagg t ht).symm
  have h0 : (0 : ℝ) ∈ Icc 0 M.T := left_mem_Icc.2 hT
  have hnn : ∀ e, 0 ≤ p x 0 e := fun e => by rw [hp0]; exact hinit x hx e
  refine ⟨hφ x hx, (isStateFlow_congr hEq).2 hp, hp0, fun σ r hσ hr hr0 => ?_⟩
  rw [cost_congr hT hEq, cost_congr hT hEq,
    cost_feedback_eq hrate hbdd hâ (hf x) (hZ x hx) hu h0 (hφ x hx) hp hnn, hp0, ← hr0]
  exact dotProduct_le_cost hrate hbdd hâ (hf x) (hZ x hx) hu h0 hσ ((isStateFlow_congr hEq).1 hr)
    fun e => by rw [hr0]; exact hinit x hx e

/-- **The aggregate is continuous in time.** If `w` is a graphon, `K` is bounded by `C_K` and
continuous in the control, the strategies `φ y` and the state distributions `p y` of the players
`y ∈ [0, 1]` are continuous in time on `[0, T]` in every state, `|p| ≤ B`, and the integrand is
measurable in `y` at every time, then `t ↦ Z^x_t` is continuous on `[0, T]` for every `x`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, Theorem 4.5 (iii). -/
theorem continuousOn_aggregate (hw : IsGraphon M.w) {CK B : ℝ}
    (hKb : ∀ a e, |M.K a e| ≤ CK) (hKc : ∀ e, Continuous fun a => M.K a e)
    {φ p : ℝ → ℝ → E → ℝ}
    (hφ : ∀ y ∈ Icc (0 : ℝ) 1, ∀ e, ContinuousOn (fun t => φ y t e) (Icc 0 M.T))
    (hp : ∀ y ∈ Icc (0 : ℝ) 1, ∀ e, ContinuousOn (fun t => p y t e) (Icc 0 M.T))
    (hpb : ∀ y t e, |p y t e| ≤ B)
    (hmeas : ∀ t ∈ Icc 0 M.T, AEStronglyMeasurable (fun y => ∑ e, M.K (φ y t e) e * p y t e)
      (volume.restrict (Icc (0 : ℝ) 1))) (x : ℝ) :
    ContinuousOn (M.aggregate φ p x) (Icc 0 M.T) := by
  have hwm : Measurable (M.w x) := hw.1.comp (measurable_const.prodMk measurable_id)
  have hw1 : ∀ y, |M.w x y| ≤ 1 := fun y => by
    rw [abs_le]; exact ⟨by linarith [(hw.2.2 x y).1], (hw.2.2 x y).2⟩
  refine continuousOn_of_dominated (bound := fun _ => Fintype.card E * (CK * B))
    (fun t ht => hwm.aestronglyMeasurable.mul (hmeas t ht)) (fun t _ => ?_)
    (integrable_const _) ?_
  · refine Filter.Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hsum : |∑ e, M.K (φ y t e) e * p y t e| ≤ Fintype.card E * (CK * B) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ e, |M.K (φ y t e) e * p y t e| ≤ ∑ _e : E, CK * B :=
            Finset.sum_le_sum fun e _ => by
              rw [abs_mul]
              exact mul_le_mul (hKb (φ y t e) e) (hpb y t e) (abs_nonneg _)
                ((abs_nonneg _).trans (hKb (φ y t e) e))
        _ = Fintype.card E * (CK * B) := by simp
    calc |M.w x y| * |∑ e, M.K (φ y t e) e * p y t e| ≤ 1 * (Fintype.card E * (CK * B)) :=
          mul_le_mul (hw1 y) hsum (abs_nonneg _) zero_le_one
      _ = Fintype.card E * (CK * B) := one_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact continuousOn_const.mul (continuousOn_finsetSum _ fun e _ =>
      ((hKc e).comp_continuousOn (hφ y hy e)).mul (hp y hy e))

omit [Fintype E] in
/-- **Exact law of large numbers for the aggregate.** Let `(Ω × I, mW, Q)` be a Fubini extension
of `P ⊗ ν`, where the players `y ∈ I` carry labels `pos y ∈ ℝ`, let the states `X(ω, y)` at a
fixed time be essentially pairwise independent across players, let `w` be a graphon and `K` be
bounded, and let the impact process be `Q`-integrable. Then for every player `x`, almost surely
`∫ w(x, pos y) K(α(y, X(ω, y)), X(ω, y)) dν(y) = ∫ w(x, pos y) E[K(α(y, X(·, y)), X(·, y))] dν(y)`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, Theorem 4.5 (ii). -/
theorem ae_integral_impact_eq [Finite E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {Ω I : Type*}
    [MeasurableSpace Ω] [MeasurableSpace I] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure I} [IsProbabilityMeasure ν] {mW : MeasurableSpace (Ω × I)}
    {Q : Measure[mW] (Ω × I)} (hQ : IsFubiniExtension P ν mW Q) (hw : IsGraphon M.w)
    {pos : I → ℝ} (hpos : Measurable pos) {X : Ω × I → E} {α : I → E → ℝ}
    (hG : Integrable (fun z => M.K (α z.2 (X z)) (X z)) Q) {CK : ℝ}
    (hK : ∀ a e, |M.K a e| ≤ CK) (hind : IsEssPairwiseIndep P ν fun y ω => X (ω, y)) (x : ℝ) :
    ∀ᵐ ω ∂P, ∫ y, M.w x (pos y) * M.K (α y (X (ω, y))) (X (ω, y)) ∂ν =
      ∫ y, M.w x (pos y) * ∫ ω', M.K (α y (X (ω', y))) (X (ω', y)) ∂P ∂ν := by
  have hind' : IsEssPairwiseIndep P ν fun y ω => M.K (α y (X (ω, y))) (X (ω, y)) := by
    filter_upwards [hind] with y hy
    filter_upwards [hy] with y' hyy'
    exact hyy'.comp (φ := fun e => M.K (α y e) e) (ψ := fun e => M.K (α y' e) e)
      (measurable_of_finite _) (measurable_of_finite _)
  exact hQ.ae_integral_mul_eq hG (fun z => hK _ _) hind'
    (hw.1.comp (measurable_const.prodMk hpos)) (D := 1) fun y => by
      rw [abs_le]; exact ⟨by linarith [(hw.2.2 x (pos y)).1], (hw.2.2 x (pos y)).2⟩

/-- **Expected impact from the state law.** If the state `Y` of a player is measurable, then
`E[K(α(Y), Y)] = ∑_e K(α(e), e) P(Y = e)`, the form of the aggregate in (2.13).

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, (2.6). -/
theorem integral_impact_eq_sum [MeasurableSpace E] [MeasurableSingletonClass E] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → E} (hY : Measurable Y)
    (α : E → ℝ) : ∫ ω, M.K (α (Y ω)) (Y ω) ∂P = ∑ e, M.K (α e) e * P.real (Y ⁻¹' {e}) := by
  have hmap : ∫ ω, M.K (α (Y ω)) (Y ω) ∂P = ∫ e, M.K (α e) e ∂(P.map Y) :=
    (integral_map (f := fun e => M.K (α e) e) hY.aemeasurable
      (measurable_of_finite _).aestronglyMeasurable).symm
  rw [hmap, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_measureReal_apply hY (measurableSet_singleton e), smul_eq_mul, mul_comm]

end Model

end Domains.Biology.Epidemiology.FiniteStateGraphonGame
