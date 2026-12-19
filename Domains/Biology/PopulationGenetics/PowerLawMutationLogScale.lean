/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Order.Cadlag
public import MathlibExt.Analysis.ODE.LocalExponentialStability

/-!
# Individual-based models with power-law mutation rate on a finite trait graph

A haploid asexual population has traits in the vertices `V` of a finite directed graph; mutations
follow the edges. Trait `v` has the birth rate `b v`, the natural death rate `d v` and the
competition `c v w / K` from the individuals of trait `w`, and each birth is a mutant with
probability `μ_K = K^{-1/α}`, its trait drawn from the law `m v`. On the time scale `log K` the
exponents `β^K_w(t) = log (1 + N^K_w (t log K)) / log K` of the sizes converge to a deterministic
piecewise affine function built from the invasion fitnesses against the successive resident
sets, which are the equilibria of the mutation-free Lotka–Volterra systems.

## Main definitions

* `Model`: the trait graph and the rates.
* `IsProcess`: the process `N^K` as a càdlàg Markov chain through its martingale problem.
* `lvField`, `HasUniqueAttractiveEquilibrium`, `HasUniqueStableEquilibrium`: the mutation-free
  Lotka–Volterra system and its equilibria.
* `invasionFitness`: the invasion fitness `f_{w,v}` of a trait `w` against residents.
* `IsLimitProfile`: the deterministic piecewise affine limit of the exponents, its invasion times
  and resident sets (the inductive construction of the source as a relation).

## Modelling choices

* The Markov chain is given through the martingale problem of its generator with bounded test
  functions on a probability space, with `càdlàg` paths.
* The equilibrium `n̄(v)` of the Lotka–Volterra system of a set `v` of traits is its unique
  globally attractive stable equilibrium in the nonnegative orthant with support in `v`, the
  residents being the traits at which it is positive.
* The inductive construction of the limit (invasion times, resident sets and the exponents of the
  source's Theorem 2.2 and the equations (2.5)–(2.6)) is stated as a relation `IsLimitProfile`.
  In each phase the exponents are the explicit phase exponents (`phaseExponent`) given by the
  exponents at the start of the phase, the equilibrium of the residents and the arrival times of
  the traits, which solve the causal system `IsArrivalTimes`; the invasion time is the first time
  at which a non-resident has the phase exponent `1`; after the construction has stopped, the
  invasion times are `∞`. The existence of the profile is stated in `WantedExt`.
* Times are real, the invasion times take values in `[0, ∞]`, the first time at which a trait
  appears is `∞` if there is none, and `T_0` is the supremum of the invasion times if the
  construction never stops.

## References

* L. Coquille, A. Kraut and C. Smadi, *Stochastic individual-based models with power law mutation
  rate on a general finite trait space*, Electron. J. Probab. 26 (2021), paper no. 123,
  <https://doi.org/10.1214/21-EJP693>, Theorem 2.7 and Proposition 2.8 (as cited by the page); read
  as the preprint arXiv:2003.03452v1 (March 2020), whose numbering is Section 2, Theorem 2.2 and
  Proposition 2.3; the published text was not checked.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.PowerLawMutationLogScale

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open MathlibExt.Analysis.ODE (IsForwardSolution IsLyapunovStable)

/-- The **natural σ-algebra** of the process `X` up to the time `s`. -/
abbrev pastSigma {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] (X : ℝ≥0 → Ω → S)
    (s : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ u ∈ Iic s, MeasurableSpace.comap (X u) inferInstance

/-- `Y` is a **martingale** on `(Ω, P)` for the natural filtration of the process `X`. -/
def IsMartingaleOf {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] (P : Measure Ω)
    (X : ℝ≥0 → Ω → S) (Y : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ t, Integrable (Y t) P) ∧
    ∀ s t : ℝ≥0, s ≤ t → ∀ A : Set Ω, MeasurableSet[pastSigma X s] A →
      ∫ w in A, Y t w ∂P = ∫ w in A, Y s w ∂P

/-- The time integral `∫₀ᵗ g(u) du` of a function of the time in `ℝ≥0`. -/
noncomputable def timeIntegral (g : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ u in (0 : ℝ)..t, g u.toNNReal

/-- The **model**: a finite directed trait graph `E` with the birth rates `b`, the death rates `d`,
the competition kernel `c` (positive on the diagonal) and the laws `m v` of the trait of a mutant
offspring of a trait `v`, supported by the out-neighbours of `v`.

Source: Coquille–Kraut–Smadi (2021), Section 2.1. -/
structure Model (V : Type*) [Fintype V] [DecidableEq V] where
  /-- The directed edges of the trait graph. -/
  E : V → V → Prop
  /-- The birth rates. -/
  b : V → ℝ
  /-- The natural death rates. -/
  d : V → ℝ
  /-- The competition imposed by `w` on `v`, before the division by `K`. -/
  c : V → V → ℝ
  /-- The law of the trait of a mutant offspring. -/
  m : V → V → ℝ
  /-- The birth rates are nonnegative. -/
  b_nonneg : ∀ v, 0 ≤ b v
  /-- The death rates are nonnegative. -/
  d_nonneg : ∀ v, 0 ≤ d v
  /-- The competition is nonnegative. -/
  c_nonneg : ∀ v w, 0 ≤ c v w
  /-- The self-competition is positive. -/
  c_diag_pos : ∀ v, 0 < c v v
  /-- The mutation kernel is nonnegative. -/
  m_nonneg : ∀ v w, 0 ≤ m v w
  /-- The mutation kernel is a probability law. -/
  m_sum : ∀ v, ∑ w, m v w = 1
  /-- A mutation is possible exactly along the edges. -/
  m_pos_iff : ∀ v w, 0 < m v w ↔ E v w

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A directed walk of length `n` from `v` to `w` in the trait graph. -/
def Reach (M : Model V) : ℕ → V → V → Prop
  | 0, v, w => v = w
  | n + 1, v, w => ∃ u, M.E v u ∧ Reach M n u w

/-- The **graph distance** `d(v, w)`: the length of the shortest directed walk from `v` to `w`,
`⊤` if there is none.

Source: Coquille–Kraut–Smadi (2021), Section 2.1. -/
noncomputable def graphDist (M : Model V) (v w : V) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : Reach M n v w), (n : ℕ∞)

/-- The distance `d(𝐯, w) = min_{v ∈ 𝐯} d(v, w)` from a set of traits. -/
noncomputable def graphDistSet (M : Model V) (s : Finset V) (w : V) : ℕ∞ :=
  s.inf fun v => graphDist M v w

/-- The **initial exponent** `(1 - d(𝐯₀, w) / α)₊` (`0` if `w` is not reachable from `𝐯₀`).

Source: Coquille–Kraut–Smadi (2021), Eq. (2.4) of the preprint. -/
noncomputable def initialExponent (M : Model V) (α : ℝ) (s : Finset V) (w : V) : ℝ :=
  if graphDistSet M s w = ⊤ then 0 else max (1 - ((graphDistSet M s w).toNat : ℝ) / α) 0

/-- The **mutation-free Lotka–Volterra system** of the set `𝐯` of traits as a vector field on the
sizes: `ṅ_w = (b_w - d_w - ∑_{v ∈ 𝐯} c_{w,v} n_v) n_w` for `w ∈ 𝐯` and `0` for the other traits.

Source: Coquille–Kraut–Smadi (2021), Eq. (2.3) of the preprint. -/
noncomputable def lvField (M : Model V) (s : Finset V) (n : V → ℝ) : V → ℝ := fun w =>
  if w ∈ s then (M.b w - M.d w - ∑ u ∈ s, M.c w u * n u) * n w else 0

/-- `n` is a **nonnegative equilibrium** of the Lotka–Volterra system of `𝐯`, with support in
`𝐯`. -/
def IsLVEquilibrium (M : Model V) (s : Finset V) (n : V → ℝ) : Prop :=
  lvField M s n = 0 ∧ (∀ w, w ∉ s → n w = 0) ∧ ∀ w, 0 ≤ n w

/-- `n` **attracts** the solutions of the Lotka–Volterra system of `𝐯` that are positive on `𝐯`
(and zero elsewhere) at time `0`. -/
def IsAttractive (M : Model V) (s : Finset V) (n : V → ℝ) : Prop :=
  ∀ x : ℝ → V → ℝ, IsForwardSolution (lvField M s) x → (∀ w ∈ s, 0 < x 0 w) →
    (∀ w, w ∉ s → x 0 w = 0) → Tendsto x atTop (𝓝 n)

/-- `n` is the **unique globally attractive stable equilibrium** of the Lotka–Volterra system of
`𝐯`: a Lyapunov stable nonnegative equilibrium that attracts every solution positive on `𝐯` and is
the only stable nonnegative equilibrium. It is the equilibrium `n̄(𝐯)` of the source.

Source: Coquille–Kraut–Smadi (2021), Section 2.1 and Theorem 2.2 (iv)(b) of the preprint. -/
def HasUniqueStableEquilibrium (M : Model V) (s : Finset V) (n : V → ℝ) : Prop :=
  IsLVEquilibrium M s n ∧ IsLyapunovStable (lvField M s) n ∧ IsAttractive M s n ∧
    ∀ n', IsLVEquilibrium M s n' → IsLyapunovStable (lvField M s) n' → n' = n

/-- `n` is the **unique positive globally attractive equilibrium** of the Lotka–Volterra system of
`𝐯`: an equilibrium positive on `𝐯` that attracts every solution positive on `𝐯`.

Source: Coquille–Kraut–Smadi (2021), Theorem 2.2 (i) of the preprint. -/
def HasPositiveAttractor (M : Model V) (s : Finset V) (n : V → ℝ) : Prop :=
  IsLVEquilibrium M s n ∧ (∀ w ∈ s, 0 < n w) ∧ IsAttractive M s n

/-- The **invasion fitness** `f_{w,𝐯} = b_w - d_w - ∑_v c_{w,v} n̄_v(𝐯)` of the trait `w` against
the residents `n̄(𝐯)` (the equilibrium `n` of the system of `𝐯`).

Source: Coquille–Kraut–Smadi (2021), Section 2.1. -/
noncomputable def invasionFitness (M : Model V) (n : V → ℝ) (w : V) : ℝ :=
  M.b w - M.d w - ∑ v, M.c w v * n v

/-- The **generator** `ℒ^K φ(N)` of the individual-based process `N^K` with the mutation
probability `μ`: births with or without mutation and deaths with the competition `c / K`.

Source: Coquille–Kraut–Smadi (2021), Eq. (2.1). -/
noncomputable def generator (M : Model V) (K μ : ℝ) (φ : (V → ℕ) → ℝ) (N : V → ℕ) : ℝ :=
  ∑ v, (φ (Function.update N v (N v + 1)) - φ N) *
      ((N v : ℝ) * M.b v * (1 - μ) + ∑ w, (N w : ℝ) * M.b w * μ * M.m w v) +
    ∑ v, (φ (Function.update N v (N v - 1)) - φ N) *
      ((N v : ℝ) * (M.d v + ∑ w, M.c v w / K * N w))

/-- **The individual-based process** `N^K`: a process on `(Ω, P)` with `càdlàg` paths in the
population sizes `V → ℕ` such that `φ(N_t) - ∫₀ᵗ ℒ^K φ(N_u) du` is a martingale for every finitely
supported `φ`, with the mutation probability `μ_K = K^{-1/α}`. (Finitely supported test functions
make `ℒ^K φ` bounded, so that initial laws with an infinite mean size are admitted.)

Source: Coquille–Kraut–Smadi (2021), Section 2.1, Eqs. (1.2) and (2.1). -/
structure IsProcess {Ω : Type*} [MeasurableSpace Ω] (M : Model V) (α K : ℝ) (P : Measure Ω)
    (X : ℝ≥0 → Ω → V → ℕ) : Prop where
  /-- Each `X t` is measurable. -/
  measurable : ∀ t, Measurable (X t)
  /-- The paths are `càdlàg`. -/
  cadlag : ∀ w, IsCadlag fun t => X t w
  /-- The martingale problem of the generator, for the finitely supported test functions. -/
  martingale : ∀ φ : (V → ℕ) → ℝ, (Function.support φ).Finite → IsMartingaleOf P X fun t w =>
    φ (X t w) - timeIntegral (fun u => generator M K (K ^ (-(1 / α))) φ (X u w)) t

/-- The **`K`-exponent** `β^K_w(t) = log (1 + N^K_w(t log K)) / log K` of the size of the trait `w`.

Source: Coquille–Kraut–Smadi (2021), Eq. (2.2). -/
noncomputable def exponent {Ω : Type*} (K : ℝ) (X : ℝ≥0 → Ω → V → ℕ) (t : ℝ≥0) (w : V)
    (ω : Ω) : ℝ :=
  Real.log (1 + (X (Real.toNNReal (Real.log K * t)) ω w : ℝ)) / Real.log K

/-- The **exponent `β_w(t)` in a phase** of the construction, from the exponents `r = β(s_{k-1})`
at the start of the phase, the equilibrium `n = n̄(𝐯_{k-1})` of the residents and the times `τ_u`
at which the traits `u` arise in the phase (the maximum formula): the maximum of `0` and, over the
traits `u` from which `w` can be reached, of
`r_u + (t - τ_u ∧ t) f_{u, 𝐯_{k-1}} - d(u, w) / α`.

Source: Coquille–Kraut–Smadi (2021), Eq. (2.5) of the preprint. -/
noncomputable def phaseExponent (M : Model V) (α : ℝ) (r n : V → ℝ) (τ : V → ℝ≥0∞) (w : V)
    (t : ℝ) : ℝ :=
  max (⨆ u : {u : V // graphDist M u w ≠ ⊤},
    r u + (t - (min (τ u) (ENNReal.ofReal t)).toReal) * invasionFitness M n u -
      ((graphDist M u w).toNat : ℝ) / α) 0

/-- `τ` are the **arrival times** of the traits in the phase that starts at the time `σ` with the
exponents `r` and the resident equilibrium `n`: the trait `w` arises at the first time `t ≥ σ`,
`t ≥ 0`, at which an in-neighbour `u` of `w` has the phase exponent `1 / α` (`∞` if there is none)
if `w` is absent at `σ` (`r_w = 0`), and at `σ` otherwise. The phase exponents (`phaseExponent`)
depend on `τ` only through the arrival times before `t`, so this fixed-point system determines
`τ`.

Source: Coquille–Kraut–Smadi (2021), Eq. (2.6) of the preprint. -/
def IsArrivalTimes (M : Model V) (α : ℝ) (r n : V → ℝ) (σ : ℝ≥0∞) (τ : V → ℝ≥0∞) : Prop :=
  ∀ w, τ w =
    if r w = 0 then
      ⨅ (t : ℝ) (_ : 0 ≤ t ∧ σ ≤ ENNReal.ofReal t ∧
          ∃ u, graphDist M u w = 1 ∧ phaseExponent M α r n τ u t = 1 / α), ENNReal.ofReal t
    else σ

/-- The construction **stops at the invasion `k`**: at the invasion time `s_k`, (a) more than one
non-resident trait has the exponent `1`, or (b) the system of the residents and the unique invader
has no unique globally attractive stable equilibrium, or (c) a non-resident trait reaches the
exponent `0` from above, or (d) a non-resident trait arises exactly at `s_k` (`arr k` are the
arrival times of the phase `k`).

Source: Coquille–Kraut–Smadi (2021), Theorem 2.2 (iv) of the preprint. -/
def Stops (M : Model V) (res : ℕ → Finset V) (β : V → ℝ → ℝ) (arr : ℕ → V → ℝ≥0∞)
    (s : ℕ → ℝ≥0∞) (k : ℕ) : Prop :=
  s k < ⊤ ∧
    ((∃ w₁ w₂, w₁ ≠ w₂ ∧ w₁ ∉ res (k - 1) ∧ w₂ ∉ res (k - 1) ∧ β w₁ (s k).toReal = 1 ∧
        β w₂ (s k).toReal = 1) ∨
      (∃ w, w ∉ res (k - 1) ∧ β w (s k).toReal = 1 ∧
        (∀ w', w' ∉ res (k - 1) → β w' (s k).toReal = 1 → w' = w) ∧
        ¬ ∃ n, HasUniqueStableEquilibrium M (insert w (res (k - 1))) n) ∨
      (∃ w, w ∉ res (k - 1) ∧ β w (s k).toReal = 0 ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < β w ((s k).toReal - ε)) ∨
      (∃ w, w ∉ res (k - 1) ∧ s k = arr k w))

/-- The **inductive construction** of the limit exponents `β`, the arrival times `arr k` of the
phases, the invasion times `s_k`, the resident sets `res k = 𝐯_k` and their equilibria
`eqm k = n̄(𝐯_k)`, as a relation: `𝐯_0` has a unique positive globally attractive equilibrium;
while the construction has not stopped, the phase `k` starts at `s_{k-1}` from the exponents
`β(s_{k-1})`, the arrival times satisfy `IsArrivalTimes`, on `[s_{k-1}, s_k]` the exponents are
the phase exponents (`phaseExponent`), `s_k` is the first time after `s_{k-1}` at which a
non-resident trait has the phase exponent `1`, and the invader joins the residents with the
equilibrium of the enlarged system; once the construction has stopped, or `s_{k-1} = ∞`, all the
later invasion times are `∞`.

Source: Coquille–Kraut–Smadi (2021), Theorem 2.2 (i)–(iii) of the preprint, with Eqs. (2.5) and
(2.6). -/
structure IsConstruction (M : Model V) (α : ℝ) (v₀ : Finset V) (s : ℕ → ℝ≥0∞)
    (res : ℕ → Finset V) (eqm : ℕ → V → ℝ) (arr : ℕ → V → ℝ≥0∞) (β : V → ℝ → ℝ) : Prop where
  /-- The initial resident set. -/
  res_zero : res 0 = v₀
  /-- The first invasion time is `0`. -/
  s_zero : s 0 = 0
  /-- The equilibrium of the initial resident set. -/
  eq_zero : HasPositiveAttractor M v₀ (eqm 0)
  /-- The arrival times of the phase `k`. -/
  arrival : ∀ k, 1 ≤ k → (∀ j, 1 ≤ j → j < k → ¬ Stops M res β arr s j) → s (k - 1) < ⊤ →
    IsArrivalTimes M α (fun u => β u (s (k - 1)).toReal) (eqm (k - 1)) (s (k - 1)) (arr k)
  /-- The exponents between the invasion times (2.5). -/
  beta_eq : ∀ k, 1 ≤ k → (∀ j, 1 ≤ j → j < k → ¬ Stops M res β arr s j) → s (k - 1) < ⊤ →
    ∀ t : ℝ, 0 ≤ t → s (k - 1) ≤ ENNReal.ofReal t → ENNReal.ofReal t ≤ s k → ∀ w,
      β w t = phaseExponent M α (fun u => β u (s (k - 1)).toReal) (eqm (k - 1)) (arr k) w t
  /-- The invasion times. -/
  s_eq : ∀ k, 1 ≤ k → (∀ j, 1 ≤ j → j < k → ¬ Stops M res β arr s j) → s (k - 1) < ⊤ →
    s k = ⨅ (t : ℝ) (_ : s (k - 1) < ENNReal.ofReal t ∧ ∃ w, w ∉ res (k - 1) ∧
      phaseExponent M α (fun u => β u (s (k - 1)).toReal) (eqm (k - 1)) (arr k) w t = 1),
        ENNReal.ofReal t
  /-- The invader joins the residents. -/
  next : ∀ k, 1 ≤ k → (∀ j, 1 ≤ j → j < k → ¬ Stops M res β arr s j) → s k < ⊤ →
    ¬ Stops M res β arr s k → ∃ w, w ∉ res (k - 1) ∧ β w (s k).toReal = 1 ∧
      HasUniqueStableEquilibrium M (insert w (res (k - 1))) (eqm k) ∧
        res k = Finset.univ.filter fun v => 0 < eqm k v
  /-- After the construction has stopped, or when `s_{k-1} = ∞`, the invasion times are `∞`. -/
  s_top : ∀ k, 1 ≤ k → ((∃ j, 1 ≤ j ∧ j < k ∧ Stops M res β arr s j) ∨ s (k - 1) = ⊤) →
    s k = ⊤

/-- **The limit profile**: the deterministic exponents `β` on `[0, T_0]` with the initial exponent
`β(0)`, and the end `T_0` of the construction: `T_0 = 0` if the initial resident set has no
unique positive globally attractive equilibrium, otherwise the construction of `IsConstruction`
with `T_0 = s_N` at the first invasion `N` at which it stops, and `T_0` the supremum of the
invasion times if it never stops. The exponents are determined on `[0, T_0]` by the
construction, and they are continuous there (including at an accumulation point `T_0` of the
invasion times).

Source: Coquille–Kraut–Smadi (2021), Theorem 2.2 of the preprint. -/
def IsLimitProfile (M : Model V) (α : ℝ) (v₀ : Finset V) (T0 : ℝ≥0∞) (s : ℕ → ℝ≥0∞)
    (res : ℕ → Finset V) (eqm : ℕ → V → ℝ) (arr : ℕ → V → ℝ≥0∞) (β : V → ℝ → ℝ) : Prop :=
  (∀ w, β w 0 = initialExponent M α v₀ w) ∧
    ((¬ ∃ n, HasPositiveAttractor M v₀ n) ∧ T0 = 0 ∨
      IsConstruction M α v₀ s res eqm arr β ∧
        (∀ w, ContinuousOn (β w) {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t ≤ T0}) ∧
        ((∃ N, IsLeast {k | 1 ≤ k ∧ Stops M res β arr s k} N ∧ T0 = s N) ∨
          ((∀ k, 1 ≤ k → ¬ Stops M res β arr s k) ∧ T0 = ⨆ k, s k)))

open Classical in
/-- The **limit of the rescaled sizes** `N_w(t) = ∑_k 1_{s_k ≤ t < s_{k+1} ≤ T_0} 1_{w ∈ 𝐯_k}
n̄_w(𝐯_k)`: the Lotka–Volterra equilibrium of the resident set between the invasion times.

Source: Coquille–Kraut–Smadi (2021), Proposition 2.3 (i) of the preprint. -/
noncomputable def limitSize (T0 : ℝ≥0∞) (s : ℕ → ℝ≥0∞) (res : ℕ → Finset V)
    (eqm : ℕ → V → ℝ) (w : V) (t : ℝ) : ℝ :=
  ∑' k : ℕ, if s (k + 1) ≤ T0 ∧ s k ≤ ENNReal.ofReal t ∧ ENNReal.ofReal t < s (k + 1) ∧
      w ∈ res k then eqm k w else 0

end Domains.Biology.PopulationGenetics.PowerLawMutationLogScale
