/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The exit time finite state projection scheme

For a minimal continuous-time Markov chain on a countable state space, the exit time finite state
projection (ETFSP) scheme of Kuntz, Thomas, Stan and Barahona computes, from a finite linear
system on a truncation `S_r` of the state space, lower bounds on the exit distribution of the chain
from a domain `D` and on its occupation measure of `D`, with computable total variation error
bounds. The module also states the analogous properties of the classical finite state projection
(FSP) of the time-`t` law.

Source: J. Kuntz, P. Thomas, G.-B. Stan and M. Barahona, "The exit time finite state projection
scheme: bounding exit distributions and occupation measures of continuous-time Markov chains",
SIAM Journal on Scientific Computing 41 (2019), A748–A769,
https://doi.org/10.1137/18M1168261; numbering as in arXiv:1801.09507,
https://arxiv.org/abs/1801.09507.
-/

@[expose] public section

namespace WantedExt.Biology.ExitTimeFiniteStateProjectionWanted

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {S Ω : Type*}

/-- A **stable, conservative rate matrix** `Q = (q(x, y))` on a state space `S`: the off-diagonal
rates are nonnegative, and for every state `x` the off-diagonal rates out of `x` sum to the finite
total rate `q(x) = -q(x, x)`. -/
def IsStableConservativeRateMatrix [DecidableEq S] (Q : S → S → ℝ) : Prop :=
  (∀ x y, x ≠ y → 0 ≤ Q x y) ∧ ∀ x, HasSum (fun y => if y = x then 0 else Q x y) (-Q x x)

/-- The **jump matrix** of a rate matrix `Q`: from a state `x` with `q(x, x) ≠ 0` the jump chain
moves to `y ≠ x` with probability `q(x, y) / (-q(x, x))`, and an absorbing state, `q(x, x) = 0`,
stays where it is. -/
noncomputable def jumpMatrix [DecidableEq S] (Q : S → S → ℝ) (x y : S) : ℝ :=
  if Q x x = 0 then (if y = x then 1 else 0) else (if y = x then 0 else Q x y / -Q x x)

/-- **The minimal chain with rate matrix `Q` and initial law `γ`**, given by its jump chain and its
holding times (Norris, *Markov Chains*, §2.6): on a probability space with measure `μ`, `Y n` is
the `n`-th state visited and `H n ∈ [0, ∞]` the time spent in it, both measurable. For every `n`,
every states `y₀, …, yₙ` and every times `s₀, …, s_{n-1} ≥ 0`,
`P(Y₀ = y₀, …, Yₙ = yₙ, H₀ > s₀, …, H_{n-1} > s_{n-1})` equals
`γ(y₀) ∏_{k<n} e^{q(y_k, y_k) s_k} Π(y_k, y_{k+1})`, where `Π` is the jump matrix: the jump
chain is a Markov chain with transition matrix `Π` started from `γ`, and given it the holding
times are independent and exponential with rates `q(Y_k) = -q(Y_k, Y_k)` (infinite at an
absorbing state). The chain is in state `Y n` during
`[J n, J (n + 1))`, where `J n = H 0 + ⋯ + H (n - 1)` (`jumpTime`), up to the explosion time
`T_∞ = sup_n J n` (`explosionTime`). -/
def IsMinimalChain [DecidableEq S] [MeasurableSpace S] [MeasurableSpace Ω] (μ : Measure Ω)
    (Q : S → S → ℝ) (γ : S → ℝ) (Y : ℕ → Ω → S) (H : ℕ → Ω → ℝ≥0∞) : Prop :=
  (∀ n, Measurable (Y n)) ∧ (∀ n, Measurable (H n)) ∧
  ∀ (n : ℕ) (y : Fin (n + 1) → S) (s : Fin n → ℝ≥0),
    μ {ω | (∀ k : Fin (n + 1), Y k ω = y k) ∧ ∀ k : Fin n, (s k : ℝ≥0∞) < H k ω} =
      ENNReal.ofReal (γ (y 0) * ∏ k : Fin n,
        Real.exp (Q (y k.castSucc) (y k.castSucc) * s k) * jumpMatrix Q (y k.castSucc) (y k.succ))

/-- The `n`-th **jump time** `J n = H 0 + ⋯ + H (n - 1)` of a chain with holding times `H`. -/
noncomputable def jumpTime (H : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range n, H k ω

/-- The **explosion time** `T_∞ = sup_n J n` of a chain with holding times `H`. -/
noncomputable def explosionTime (H : ℕ → Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n, jumpTime H n ω

/-- The **exit time** from a set `A` of states of the chain with jump chain `Y` and holding times
`H`: the jump time `J m` of the first index `m` with `Y m ∉ A`, and `∞` if the jump chain never
leaves `A`. For the minimal chain it is almost surely the exit time
`inf {t < T_∞ : X_t ∉ A}` of the path. -/
noncomputable def exitTime (Y : ℕ → Ω → S) (H : ℕ → Ω → ℝ≥0∞) (A : Set S) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : Y n ω ∉ A), jumpTime H n ω

open Classical in
/-- The **ETFSP occupation approximation** `ν^r(t, x)` on a truncation `S_r` with final time `t_f`:
with `D_r = D ∩ S_r`, it is the solution `ν^r(t) = γ|_{D_r} e^{t Q_{D_r}}` of the finite linear
system `ν̇^r(t, x) = ∑_{y ∈ D_r} ν^r(t, y) q(y, x)`, `ν^r(0, x) = γ(x)` (`x ∈ D_r`), on
`[0, t_f]`, extended by `0` outside `D_r` and outside `[0, t_f]`. -/
noncomputable def etfspOccupation (Q : S → S → ℝ) (γ : S → ℝ) (D : Set S) (Sr : Finset S)
    (tf t : ℝ) (x : S) : ℝ :=
  if hx : x ∈ Sr.filter (· ∈ D) then
    if 0 ≤ t ∧ t ≤ tf then
      Matrix.vecMul (fun y : Sr.filter (· ∈ D) => γ y)
        (NormedSpace.exp (t • Matrix.of fun y z : Sr.filter (· ∈ D) => Q y z)) ⟨x, hx⟩
    else 0
  else 0

open Classical in
/-- The **ETFSP exit density approximation** `μ^r(t, x) = ∑_{y ∈ D_r} ν^r(t, y) q(y, x)` for
`x ∈ S_r \ D` and `t ∈ [0, t_f]`, extended by `0` elsewhere: the rate of jumps from `D_r` into
`x`. -/
noncomputable def etfspExit (Q : S → S → ℝ) (γ : S → ℝ) (D : Set S) (Sr : Finset S)
    (tf t : ℝ) (x : S) : ℝ :=
  if x ∈ Sr ∧ x ∉ D ∧ 0 ≤ t ∧ t ≤ tf then
    ∑ y ∈ Sr.filter (· ∈ D), etfspOccupation Q γ D Sr tf t y * Q y x
  else 0

open Classical in
/-- The **FSP approximation** `p^r_t = γ|_{S_r} e^{t Q_{S_r}}` of the time-`t` law on a
truncation `S_r`, for `t ≥ 0`, extended by `0` outside `S_r` and for `t < 0`. -/
noncomputable def fspApprox (Q : S → S → ℝ) (γ : S → ℝ) (Sr : Finset S) (t : ℝ) (x : S) : ℝ :=
  if hx : x ∈ Sr then
    if 0 ≤ t then
      Matrix.vecMul (fun y : Sr => γ y) (NormedSpace.exp (t • Matrix.of fun y z : Sr => Q y z))
        ⟨x, hx⟩
    else 0
  else 0

open Classical in
/-- `p̂` is the **minimal nonnegative solution** of the forward equation of the chain stopped on
leaving `D`, `d/dt p̂_t(x) = ∑_{y ∈ D} p̂_t(y) q(y, x)` for `t ≥ 0` (one-sided at `t = 0`), with
`p̂_0 = γ`: `p̂` is nonnegative on `[0, ∞)`, the sums converge, and `p̂_t(x) ≤ p_t(x)` for
every `t ≥ 0` and every other such solution `p`. -/
def IsMinimalStoppedForwardSolution (Q : S → S → ℝ) (γ : S → ℝ) (D : Set S)
    (p : ℝ → S → ℝ) : Prop :=
  let IsSolution : (ℝ → S → ℝ) → Prop := fun p =>
    (∀ t x, 0 ≤ t → 0 ≤ p t x) ∧ (∀ x, p 0 x = γ x) ∧
    (∀ t x, 0 ≤ t → Summable fun y => if y ∈ D then p t y * Q y x else 0) ∧
    ∀ t x, 0 ≤ t → HasDerivWithinAt (fun s => p s x)
      (∑' y, if y ∈ D then p t y * Q y x else 0) (Ici 0) t
  IsSolution p ∧ ∀ p', IsSolution p' → ∀ t x, 0 ≤ t → p t x ≤ p' t x

open Classical in
/-- **The exit time finite state projection scheme** (Kuntz, Thomas, Stan and Barahona,
Theorem 1.1, with Theorems 2.5 and 2.6 and Corollary 3.1). Let `X` be the minimal chain
(`IsMinimalChain`) on a countable state space `S` with a stable, conservative rate matrix `Q`
(`IsStableConservativeRateMatrix`), initial law `γ` and explosion time `T_∞`. Let `D ⊆ S` with
`∑_{x ∈ D} γ(x) |q(x, x)| < ∞`, let `τ` be the exit time from `D` (`exitTime`), and let
`X_τ` be the state entered at `τ`. Let `S₀ ⊆ S₁ ⊆ ⋯` be finite truncations with exit times
`τ_r`, and `0 ≤ t⁰_f ≤ t¹_f ≤ ⋯` final times.

The ETFSP approximations are:
* `ν^r` (`etfspOccupation`), and `μ^r` (`etfspExit`) with an atom
  `γ(x)` at time `0` at each `x ∈ S_r \ D`;
* the error bound `ε_r = 1 - γ(S_r \ D) - ∑_{x ∈ S_r \ D} ∫₀^{t^r_f} μ^r(t, x) dt`.

For a minimal nonnegative solution `p̂` of the stopped forward equation
(`IsMinimalStoppedForwardSolution`), which exists, put `ν(t, x) = 1_D(x) p̂_t(x)` and
`μ(t, x) = 1_{D^c}(x) ∑_{y ∈ D} p̂_t(y) q(y, x)`. Write
`‖μ - μ^r‖ = ∑_x |1_{D^c}(x) γ(x) - 1_{S_r \ D}(x) γ(x)| + ∑_x ∫₀^∞ |μ(t, x) - μ^r(t, x)| dt` and
`‖ν - ν^r‖ = ∑_x ∫₀^∞ |ν(t, x) - ν^r(t, x)| dt`. These are the total variation norms of the
differences of the measures `1_{D^c}(x) γ(x) δ₀(dt) + μ(t, x) dt` and its approximation, and of
`ν(t, x) dt` and `ν^r(t, x) dt`, on `[0, ∞) × S`. For the time and space marginals the sums over
`x` and the integrals over `t` are taken first.

Then:

0. *(Analytical characterization.)*
   * The occupation measure has density `ν`: `P(X_t = x, t < τ ∧ T_∞) = ν(t, x)` for `t ≥ 0`.
   * The exit distribution splits into the atom `1_{D^c}(x) γ(x) δ₀` and the density
     `μ(·, x)`, continuous on `[0, ∞)`: for every Borel `A ⊆ ℝ`,
     `P(τ < ∞, τ ∈ A, X_τ = x) = 1_A(0) 1_{D^c}(x) γ(x) + ∫_{A ∩ [0, ∞)} μ(t, x) dt`.
1. *(Lower bounds.)* For `t ≥ 0`, `μ^r(t, x) ≤ μ^{r+1}(t, x)`, `μ^r(t, x) ≤ μ(t, x)`,
   `ν^r(t, x) ≤ ν^{r+1}(t, x)` and `ν^r(t, x) ≤ ν(t, x)`.
2. *(Masses.)*
   * `ν^r(t, x) = P(X_t = x, t < τ ∧ τ_r)` for `0 ≤ t ≤ t^r_f`, so the mass of `ν^r` is
     `E[τ ∧ τ_r ∧ t^r_f]`.
   * The mass of `μ^r` is `P(τ ≤ t^r_f, τ < τ_r)`.
3. *(Computable error bounds.)*
   * `‖μ - μ^r‖ = P(τ < ∞) - P(τ ≤ t^r_f, τ < τ_r) ≤ ε_r`, with equality iff
     `P(τ < ∞) = 1`.
   * If `E[τ ∧ T_∞] < ∞`, then `‖ν - ν^r‖ = E[τ ∧ T_∞] - E[τ ∧ τ_r ∧ t^r_f]`, and
     `‖ν - ν^r‖ ≤ E[τ] - ∑_{x ∈ D_r} ∫₀^{t^r_f} ν^r(t, x) dt` (in `[0, ∞]`).
4. *(Monotonicity.)* `‖μ - μ^r‖` and `ε_r` are nonincreasing in `r`. If `E[τ ∧ T_∞] < ∞`, so
   are `‖ν - ν^r‖` and its bound in item 3.
5. *(Convergence.)* If `⋃_r S_r = S` and `t^r_f → ∞`:
   * `‖μ - μ^r‖ → 0`, together with the total variation distances of the time and space
     marginals, and `ε_r → 0` iff `P(τ < ∞) = 1`;
   * if moreover `E[τ ∧ T_∞] < ∞`, then `‖ν - ν^r‖ → 0`, together with its marginals.
6. *(FSP, Theorem 2.5.)* With `p_t(x) = P(X_t = x, t < T_∞)` and the FSP approximation `p^r_t`
   (`fspApprox`), for `t ≥ 0`:
   * `p^r_t(x)` is nondecreasing in `r` and at most `p_t(x)`;
   * `p^r_t(S_r) = P(t < τ_r)`;
   * `∑_x |p_t(x) - p^r_t(x)| = P(t < T_∞) - P(t < τ_r) ≤ 1 - p^r_t(S_r)`, with equality for every
     `r` and `t ≥ 0` iff the chain is non-explosive, `P(T_∞ = ∞) = 1`;
   * if `⋃_r S_r = S`, then `∑_x |p_t(x) - p^r_t(x)| → 0`.

Sources: J. Kuntz, P. Thomas, G.-B. Stan and M. Barahona, SIAM Journal on Scientific Computing 41
(2019), A748–A769, https://doi.org/10.1137/18M1168261; numbering as in arXiv:1801.09507,
https://arxiv.org/abs/1801.09507: Theorem 1.1 (the ETFSP scheme), Theorem 2.5 (the FSP
scheme), Theorem 2.6 (characterization of the exit distribution and the occupation measure) and
Corollary 3.1 (marginals). The mass and error identities count the exits strictly before `τ_r`
and use `τ ∧ τ_r ∧ t^r_f` for the occupation mass; the printed Theorem 1.1(ii)–(iii) uses the
indicator of `τ ≤ τ_r`. -/
theorem_wanted etfsp_bounds [DecidableEq S] [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Q : S → S → ℝ) (hQ : IsStableConservativeRateMatrix Q) (γ : S → ℝ) (hγ0 : ∀ x, 0 ≤ γ x)
    (hγ1 : HasSum γ 1) (Y : ℕ → Ω → S) (H : ℕ → Ω → ℝ≥0∞) (hX : IsMinimalChain μ Q γ Y H)
    (D : Set S) (hγD : Summable fun x => if x ∈ D then γ x * |Q x x| else 0)
    (Sr : ℕ → Finset S) (hSr : Monotone Sr) (tf : ℕ → ℝ) (htf : Monotone tf)
    (htf0 : ∀ r, 0 ≤ tf r) :
    let J := jumpTime H
    let Tinf := explosionTime H
    let τ := exitTime Y H D
    let τr : ℕ → Ω → ℝ≥0∞ := fun r => exitTime Y H (Sr r)
    let νr : ℕ → ℝ → S → ℝ := fun r => etfspOccupation Q γ D (Sr r) (tf r)
    let μr : ℕ → ℝ → S → ℝ := fun r => etfspExit Q γ D (Sr r) (tf r)
    let atom : S → ℝ := fun x => if x ∈ D then 0 else γ x
    let atomr : ℕ → S → ℝ := fun r x => if x ∈ Sr r ∧ x ∉ D then γ x else 0
    let massνr : ℕ → ℝ := fun r => ∑ x ∈ Sr r, ∫ t in (0 : ℝ)..tf r, νr r t x
    let pExit : ℝ := μ.real {ω | τ ω < ⊤}
    let pExitr : ℕ → ℝ := fun r =>
      μ.real {ω | τ ω ≤ ENNReal.ofReal (tf r) ∧ τ ω < τr r ω}
    let meanStop : ℕ → ℝ := fun r =>
      ∫ ω, (min (min (τ ω) (τr r ω)) (ENNReal.ofReal (tf r))).toReal ∂μ
    let ε : ℕ → ℝ := fun r =>
      1 - ∑ x ∈ Sr r, atomr r x - ∑ x ∈ Sr r, ∫ t in (0 : ℝ)..tf r, μr r t x
    let pt : ℝ → S → ℝ := fun t x => μ.real {ω | ∃ n, J n ω ≤ ENNReal.ofReal t ∧
      ENNReal.ofReal t < J (n + 1) ω ∧ Y n ω = x}
    let pr : ℕ → ℝ → S → ℝ := fun r => fspApprox Q γ (Sr r)
    (∃ p, IsMinimalStoppedForwardSolution Q γ D p) ∧
    ∀ p, IsMinimalStoppedForwardSolution Q γ D p →
      let ν : ℝ → S → ℝ := fun t x => if x ∈ D then p t x else 0
      let μd : ℝ → S → ℝ := fun t x =>
        if x ∈ D then 0 else ∑' y, if y ∈ D then p t y * Q y x else 0
      let tvμ : ℕ → ℝ := fun r =>
        ∑' x, |atom x - atomr r x| + ∑' x, ∫ t in Ici 0, |μd t x - μr r t x|
      let tvμTime : ℕ → ℝ := fun r =>
        |∑' x, (atom x - atomr r x)| + ∫ t in Ici 0, |∑' x, (μd t x - μr r t x)|
      let tvμSpace : ℕ → ℝ := fun r =>
        ∑' x, |(atom x + ∫ t in Ici 0, μd t x) - (atomr r x + ∫ t in Ici 0, μr r t x)|
      let tvν : ℕ → ℝ := fun r => ∑' x, ∫ t in Ici 0, |ν t x - νr r t x|
      let tvνTime : ℕ → ℝ := fun r => ∫ t in Ici 0, |∑' x, (ν t x - νr r t x)|
      let tvνSpace : ℕ → ℝ := fun r =>
        ∑' x, |(∫ t in Ici 0, ν t x) - ∫ t in Ici 0, νr r t x|
      let boundν : ℕ → ℝ≥0∞ := fun r => (∫⁻ ω, τ ω ∂μ) - ENNReal.ofReal (massνr r)
      let finiteMean : Prop := (∫⁻ ω, min (τ ω) (Tinf ω) ∂μ) < ⊤
      -- 0. the analytical characterization
      (∀ t x, 0 ≤ t → μ.real {ω | ∃ n, J n ω ≤ ENNReal.ofReal t ∧
          ENNReal.ofReal t < J (n + 1) ω ∧ Y n ω = x ∧ ∀ k ≤ n, Y k ω ∈ D} = ν t x) ∧
      (∀ x (A : Set ℝ), MeasurableSet A →
        μ.real {ω | ∃ m, (∀ k < m, Y k ω ∈ D) ∧ Y m ω = x ∧ x ∉ D ∧ J m ω < ⊤ ∧
          (J m ω).toReal ∈ A} =
          (if (0 : ℝ) ∈ A then atom x else 0) + ∫ t in A ∩ Ici 0, μd t x) ∧
      (∀ x, ContinuousOn (fun t => μd t x) (Ici 0)) ∧
      -- 1. lower bounds
      (∀ r t x, 0 ≤ t → μr r t x ≤ μr (r + 1) t x ∧ μr r t x ≤ μd t x ∧
        νr r t x ≤ νr (r + 1) t x ∧ νr r t x ≤ ν t x) ∧
      -- 2. masses
      (∀ r t x, 0 ≤ t → t ≤ tf r → νr r t x = μ.real {ω | ∃ n, J n ω ≤ ENNReal.ofReal t ∧
          ENNReal.ofReal t < J (n + 1) ω ∧ Y n ω = x ∧ ∀ k ≤ n, Y k ω ∈ D ∧ Y k ω ∈ Sr r}) ∧
      (∀ r, massνr r = meanStop r) ∧
      (∀ r, ∑ x ∈ Sr r, atomr r x + ∑ x ∈ Sr r, ∫ t in (0 : ℝ)..tf r, μr r t x = pExitr r) ∧
      -- 3. computable error bounds
      (∀ r, tvμ r = pExit - pExitr r ∧ tvμ r ≤ ε r ∧ (tvμ r = ε r ↔ pExit = 1)) ∧
      (finiteMean → ∀ r,
        tvν r = (∫ ω, (min (τ ω) (Tinf ω)).toReal ∂μ) - meanStop r ∧
        ENNReal.ofReal (tvν r) ≤ boundν r) ∧
      -- 4. monotonicity
      (∀ r, tvμ (r + 1) ≤ tvμ r ∧ ε (r + 1) ≤ ε r) ∧
      (finiteMean → ∀ r, tvν (r + 1) ≤ tvν r ∧ boundν (r + 1) ≤ boundν r) ∧
      -- 5. convergence
      ((⋃ r, (Sr r : Set S)) = univ → Tendsto tf atTop atTop →
        Tendsto tvμ atTop (𝓝 0) ∧ Tendsto tvμTime atTop (𝓝 0) ∧
        Tendsto tvμSpace atTop (𝓝 0) ∧ (Tendsto ε atTop (𝓝 0) ↔ pExit = 1) ∧
        (finiteMean → Tendsto tvν atTop (𝓝 0) ∧ Tendsto tvνTime atTop (𝓝 0) ∧
          Tendsto tvνSpace atTop (𝓝 0))) ∧
      -- 6. the classical finite state projection
      (∀ r t x, 0 ≤ t → pr r t x ≤ pr (r + 1) t x ∧ pr r t x ≤ pt t x) ∧
      (∀ r t, 0 ≤ t → ∑ x ∈ Sr r, pr r t x = μ.real {ω | ENNReal.ofReal t < τr r ω}) ∧
      (∀ r t, 0 ≤ t →
        ∑' x, |pt t x - pr r t x| =
          μ.real {ω | ENNReal.ofReal t < Tinf ω} - μ.real {ω | ENNReal.ofReal t < τr r ω} ∧
        ∑' x, |pt t x - pr r t x| ≤ 1 - ∑ x ∈ Sr r, pr r t x) ∧
      ((∀ r t, 0 ≤ t → ∑' x, |pt t x - pr r t x| = 1 - ∑ x ∈ Sr r, pr r t x) ↔
        μ.real {ω | Tinf ω = ⊤} = 1) ∧
      ((⋃ r, (Sr r : Set S)) = univ →
        ∀ t, 0 ≤ t → Tendsto (fun r => ∑' x, |pt t x - pr r t x|) atTop (𝓝 0))

end WantedExt.Biology.ExitTimeFiniteStateProjectionWanted
