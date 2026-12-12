/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Independence.Conditional

/-!
# Plant–pollinator networks: the individual-based model and its limits

A community of `n` plant species and `m` pollinator species interacts through a bipartite network.
The harvesting weight `c i j ≥ 0` of the link between the plant species `i` and the pollinator
species `j` is `0` when they are not linked (`Network`). With the carrying capacity `K`, an
individual of plant species `i` gains the resource `∑_j c i j A_j / K`, with `A_j` the number of
individuals of the pollinator species `j`, and an individual of pollinator species `j` gains
`∑_i c i j P_i / K`. Individuals give birth at the rates `b^P(R)`, `b^A(R)` and die at the rates
`d^P(R)`, `d^A(R)`, plus the competition terms `∑_ℓ k i ℓ P_ℓ / K` and `∑_ℓ h j ℓ A_ℓ / K`
(`Network.rateMeasure`, the jump rates of the Markov chain of the numbers of individuals).

## Main definitions

* `Rates`: the birth and death rate functions of the plants and the pollinators, and their growth
  rates `gP`, `gA`.
* `Network`: the weights `c`, `k`, `h`.
* `Network.field`, `Network.IsOdeSolution`: the Lotka–Volterra-type system of ordinary
  differential equations of the large-abundance limit.
* `Network.rateMeasure`: the jump rates of the individual-based chain.
* `IsStationaryState`: a stationary state of the integro-differential system of the continuum limit,
  a pair of finite measures on `[0, 1]`.

## References

* S. Billiard, H. Leman, T. Rey and V. C. Tran, *Continuous limits of large plant-pollinator random
  networks and some applications*, MathematicS In Action 14 (2026), 23–54,
  <https://doi.org/10.5802/msia.42>; open copy arXiv:2201.05219, whose numbering is used:
  Assumption 1.5, Definition 1.6, Proposition 2.1, system (2.3), Proposition 2.3, Section 3,
  Proposition 3.2, Section 4.
-/

@[expose] public section

namespace Domains.Biology.Ecology.PlantPollinatorNetwork

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
open MathlibExt.Probability.Martingale (SkorokhodSpace)
open MathlibExt.Probability.LogisticBranching (Sample path toSkorokhod)

/-- The **rate functions** of the plants and the pollinators: the individual birth rates `bP`, `bA`
and death rates `dP`, `dA` as functions of the resource gained.

Source: Billiard–Leman–Rey–Tran (2026), Section 1.3. -/
structure Rates where
  /-- The individual birth rate of a plant. -/
  bP : ℝ → ℝ
  /-- The individual birth rate of a pollinator. -/
  bA : ℝ → ℝ
  /-- The individual death rate of a plant, without competition. -/
  dP : ℝ → ℝ
  /-- The individual death rate of a pollinator, without competition. -/
  dA : ℝ → ℝ

/-- The **growth rate** `g^P(R) = b^P(R) - d^P(R)` of the plants.

Source: Billiard–Leman–Rey–Tran (2026), equation (1.7). -/
def Rates.gP (r : Rates) (R : ℝ) : ℝ :=
  r.bP R - r.dP R

/-- The **growth rate** `g^A(R) = b^A(R) - d^A(R)` of the pollinators.

Source: Billiard–Leman–Rey–Tran (2026), equation (1.7). -/
def Rates.gA (r : Rates) (R : ℝ) : ℝ :=
  r.bA R - r.dA R

/-- The assumptions of **Assumption 1.5 (i)** on the rate functions: the birth rates are bounded
and all four rates are locally Lipschitz on `[0, ∞)`; moreover the rates are nonnegative, as rates
are.

Source: Billiard–Leman–Rey–Tran (2026), Assumption 1.5 (i). -/
structure Rates.IsAdmissible (r : Rates) : Prop where
  /-- The rates are nonnegative. -/
  nonneg : (∀ R, 0 ≤ r.bP R) ∧ (∀ R, 0 ≤ r.bA R) ∧ (∀ R, 0 ≤ r.dP R) ∧ (∀ R, 0 ≤ r.dA R)
  /-- The birth rates are bounded. -/
  bounded : (∃ M, ∀ R, r.bP R ≤ M) ∧ ∃ M, ∀ R, r.bA R ≤ M
  /-- The four rates are locally Lipschitz on `[0, ∞)`. -/
  locallyLipschitz : LocallyLipschitzOn (Ici (0 : ℝ)) r.bP ∧ LocallyLipschitzOn (Ici (0 : ℝ)) r.bA ∧
    LocallyLipschitzOn (Ici (0 : ℝ)) r.dP ∧ LocallyLipschitzOn (Ici (0 : ℝ)) r.dA

/-- The **network** of `n` plant species and `m` pollinator species: the harvesting weights
`c i j` of the links between the plant `i` and the pollinator `j` (`0` if they are not linked), and
the competition weights `k i ℓ = k (x i, x ℓ) / n` among the plants and `h j ℓ = h (y j, y ℓ) / m`
among the pollinators.

Source: Billiard–Leman–Rey–Tran (2026), Section 1 and equation (2.3). -/
structure Network (n m : ℕ) where
  /-- The harvesting weights, `0` for species that are not linked. -/
  c : Matrix (Fin n) (Fin m) ℝ
  /-- The competition weights among the plants. -/
  k : Matrix (Fin n) (Fin n) ℝ
  /-- The competition weights among the pollinators. -/
  h : Matrix (Fin m) (Fin m) ℝ

variable {n m : ℕ}

/-- The weights are nonnegative. -/
def Network.IsAdmissible (N : Network n m) : Prop :=
  (∀ i j, 0 ≤ N.c i j) ∧ (∀ i l, 0 ≤ N.k i l) ∧ ∀ j l, 0 ≤ N.h j l

/-- The **species** of the community: the `n` plant species and the `m` pollinator species,
`inl i` and `inr j`. Abundances are functions on the species. -/
abbrev Species (n m : ℕ) := Fin n ⊕ Fin m

/-- The **resource** `∑_{j ∼ i} c i j A_j` gained by an individual of plant species `i` from the
abundances `x` (of all the species; only those of the pollinators count).

Source: Billiard–Leman–Rey–Tran (2026), equation (1.5). -/
def Network.plantResource (N : Network n m) (x : Species n m → ℝ) (i : Fin n) : ℝ :=
  ∑ j, N.c i j * x (Sum.inr j)

/-- The **resource** `∑_{i ∼ j} c i j P_i` gained by an individual of pollinator species `j` from
the abundances `x` (of all the species; only those of the plants count).

Source: Billiard–Leman–Rey–Tran (2026), equation (1.6). -/
def Network.pollinatorResource (N : Network n m) (x : Species n m → ℝ) (j : Fin m) : ℝ :=
  ∑ i, N.c i j * x (Sum.inl i)

/-- The **vector field** of the Lotka–Volterra-type system on the abundances `x = (P, A)`:
`P_i (g^P (∑_j c i j A_j) - ∑_ℓ k i ℓ P_ℓ)` for the plant species `i` and
`A_j (g^A (∑_i c i j P_i) - ∑_ℓ h j ℓ A_ℓ)` for the pollinator species `j`.

Source: Billiard–Leman–Rey–Tran (2026), system (2.3). -/
def Network.field (r : Rates) (N : Network n m) (x : Species n m → ℝ) : Species n m → ℝ :=
  Sum.elim (fun i => x (Sum.inl i) * (r.gP (N.plantResource x i) - ∑ l, N.k i l * x (Sum.inl l)))
    (fun j => x (Sum.inr j) *
      (r.gA (N.pollinatorResource x j) - ∑ l, N.h j l * x (Sum.inr l)))

/-- `x` is a **solution** of the system `x' = field x` from `x₀`: `x 0 = x₀` and `x` has the right
derivative `field x t` at every `t ≥ 0`.

Source: Billiard–Leman–Rey–Tran (2026), system (2.3) and Proposition 2.1. -/
def Network.IsOdeSolution (r : Rates) (N : Network n m) (x₀ : Species n m → ℝ)
    (x : ℝ → Species n m → ℝ) : Prop :=
  x 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivWithinAt x (N.field r (x t)) (Ici t) t

/-- The **states** of the individual-based model: the numbers of individuals of the species. -/
abbrev State (n m : ℕ) := Species n m → ℕ

/-- The **jump rates** of the individual-based model with carrying capacity `K` from the state
`s`: the sum over the plant species `i` of
* `s i · b^P (R_i)` at `s + e_i` (a birth) and
* `s i · (d^P (R_i) + ∑_ℓ k i ℓ s ℓ / K)` at `s - e_i` (a death, with the competition),

with `R_i = ∑_j c i j s j / K`, and the sum over the pollinator species `j` of the analogous births
and deaths with `R_j = ∑_i c i j s i / K` and the competition `∑_ℓ h j ℓ s ℓ / K`; a negative rate
counts as `0` (all the rates are nonnegative under `Rates.IsAdmissible` and
`Network.IsAdmissible`).

Source: Billiard–Leman–Rey–Tran (2026), Section 1.3 and Definition 1.6. -/
noncomputable def Network.rateMeasure (r : Rates) (N : Network n m) (K : ℕ) (s : State n m) :
    Measure (State n m) :=
  (∑ i, ((s (Sum.inl i) : ℝ≥0∞) *
      ENNReal.ofReal (r.bP (N.plantResource (fun a => (s a : ℝ) / K) i))) •
        Measure.dirac (Function.update s (Sum.inl i) (s (Sum.inl i) + 1))) +
    (∑ i, ((s (Sum.inl i) : ℝ≥0∞) *
      ENNReal.ofReal (r.dP (N.plantResource (fun a => (s a : ℝ) / K) i) +
        ∑ l, N.k i l * (s (Sum.inl l) : ℝ) / K)) •
        Measure.dirac (Function.update s (Sum.inl i) (s (Sum.inl i) - 1))) +
    (∑ j, ((s (Sum.inr j) : ℝ≥0∞) *
      ENNReal.ofReal (r.bA (N.pollinatorResource (fun a => (s a : ℝ) / K) j))) •
        Measure.dirac (Function.update s (Sum.inr j) (s (Sum.inr j) + 1))) +
    (∑ j, ((s (Sum.inr j) : ℝ≥0∞) *
      ENNReal.ofReal (r.dA (N.pollinatorResource (fun a => (s a : ℝ) / K) j) +
        ∑ l, N.h j l * (s (Sum.inr l) : ℝ) / K)) •
        Measure.dirac (Function.update s (Sum.inr j) (s (Sum.inr j) - 1)))

/-- The **squared noise coefficient** of the species `a` at the abundances `x`: for a plant species
`i`, `(b^P (R_i) + d^P (R_i) + ∑_ℓ k i ℓ x_ℓ) x_i` with `R_i = ∑_j c i j x_j` the resource, and
for a pollinator species `j` the analogous quantity. It is the rate of the quadratic variation of
the martingale part of the abundance of the species `a` (births, deaths and competition).

Source: Billiard–Leman–Rey–Tran (2026), equation (1.15) and equation (2.7). -/
def Network.noise (r : Rates) (N : Network n m) (x : Species n m → ℝ) : Species n m → ℝ :=
  Sum.elim
    (fun i => (r.bP (N.plantResource x i) + r.dP (N.plantResource x i) +
      ∑ l, N.k i l * x (Sum.inl l)) * x (Sum.inl i))
    (fun j => (r.bA (N.pollinatorResource x j) + r.dA (N.pollinatorResource x j) +
      ∑ l, N.h j l * x (Sum.inr l)) * x (Sum.inr j))

/-- The **generator of the limiting fluctuations** at time `s` along the solution `x` of the
system: for `f : ℝ^{species} → ℝ` and `z`,
`∑_a (D field (x s) z)_a ∂_a f (z) + (1 / 2) ∑_a noise (x s) a ∂_a² f (z)`, with `D field (x s)`
the derivative (`fderiv`) of the vector field at `x s` (the linearised system) and `∂_a`, `∂_a²`
the first and second partial derivatives in the direction of the species `a`.

Source: Billiard–Leman–Rey–Tran (2026), equation (2.7). -/
noncomputable def Network.fluctuationGenerator (r : Rates) (N : Network n m)
    (x : ℝ → Species n m → ℝ) (s : ℝ) (f : (Species n m → ℝ) → ℝ) (z : Species n m → ℝ) : ℝ :=
  ∑ a, fderiv ℝ (N.field r) (x s) z a * fderiv ℝ f z (Pi.single a 1) +
    (1 / 2) * ∑ a, N.noise r (x s) a *
      fderiv ℝ (fun w => fderiv ℝ f w (Pi.single a 1)) z (Pi.single a 1)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `η` solves the **linear stochastic differential equations of the fluctuations** around the
solution `x` of the system, started at the deterministic vector `η₀`, with respect to the
filtration `ℱ` and the measure `μ`: `η` has continuous paths, `η 0 = η₀`, `η` is adapted, and for
every `C²` function `f` with compact support
`f (η t) - f (η 0) - ∫₀ᵗ fluctuationGenerator r N x s f (η s) ds` is an `ℱ`-martingale. This is the
martingale problem of the equation `dη = D field (x t) η dt + diag (noise (x t)) ^ (1 / 2) dW`
driven by independent standard Brownian motions, one for each species.

Source: Billiard–Leman–Rey–Tran (2026), equation (2.7). -/
def Network.IsFluctuationSolution (r : Rates) (N : Network n m) (x : ℝ → Species n m → ℝ)
    (η₀ : Species n m → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω)
    (η : ℝ≥0 → Ω → Species n m → ℝ) : Prop :=
  (∀ ω, η 0 ω = η₀) ∧ (∀ ω, Continuous fun t => η t ω) ∧ StronglyAdapted ℱ η ∧
    ∀ f : (Species n m → ℝ) → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      Martingale (fun t ω => f (η t ω) - f (η 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ), N.fluctuationGenerator r x s f (η (Real.toNNReal s) ω)) ℱ μ

/-- The **paths in the product of Skorokhod spaces** `D([0, T])^ι` of a finite family of real
processes, with the sup of the Skorokhod distances of the coordinates (the product topology) and
its Borel σ-algebra. A family converges in distribution to a family of continuous processes in the
product if and only if it does in the Skorokhod space `D([0, T], ℝ^ι)` of the vector processes. -/
def VecSkorokhod (ι : Type) (T : ℝ) : Type := ι → SkorokhodSpace T

variable {ι : Type} [Fintype ι] {T : ℝ}

noncomputable instance : PseudoEMetricSpace (VecSkorokhod ι T) :=
  inferInstanceAs (PseudoEMetricSpace (ι → SkorokhodSpace T))

noncomputable instance : MeasurableSpace (VecSkorokhod ι T) := borel _

instance : BorelSpace (VecSkorokhod ι T) := ⟨rfl⟩

/-- The **fluctuations of the individual-based model** around the solution `x` of the system, in
the product of Skorokhod spaces: the path on `[0, T]` of `t ↦ √K (S_t / K - x t)`, with `S_t` the
state at time `t` of the jump–hold chain with the jump rates `N.rateMeasure r K`
(`MathlibExt.Probability.LogisticBranching.path`).

Source: Billiard–Leman–Rey–Tran (2026), equation (2.6). -/
noncomputable def Network.fluctuationPath (r : Rates) (N : Network n m) (x : ℝ → Species n m → ℝ)
    (K : ℕ) (T : ℝ) (ω : Sample (State n m)) : VecSkorokhod (Species n m) T :=
  fun a => toSkorokhod fun t => Real.sqrt K *
    ((path (N.rateMeasure r K) ω (t : ℝ) a : ℝ) / K - x t a)

/-- The path on `[0, T]` of a family of real processes `η a`, in the product of Skorokhod spaces
(`MathlibExt.Probability.LogisticBranching.restrictPath`). -/
noncomputable def restrictVec (T : ℝ) (η : ℝ≥0 → Ω → ι → ℝ) (ω : Ω) : VecSkorokhod ι T :=
  fun a => MathlibExt.Probability.LogisticBranching.restrictPath T (fun t ω => η t ω a) ω

/-- A **stationary state** of the integro-differential system of the continuum limit with
constant competition kernels `k` (among plants) and `h` (among pollinators) and interaction kernel
`ψ = c ϕ`: a pair of finite measures `P`, `A` on `[0, 1]` such that for every nonnegative bounded
continuous `f`,
`0 = ∫ f(x) [gP (∫ ψ(x, y) A(dy)) - k P([0, 1])] P(dx)` and
`0 = ∫ f(y) [gA (∫ ψ(x, y) P(dx)) - h A([0, 1])] A(dy)`.

Source: Billiard–Leman–Rey–Tran (2026), equations (4.6)–(4.8). -/
def IsStationaryState (gP gA : ℝ → ℝ) (k h : ℝ) (ψ : ℝ → ℝ → ℝ) (P A : Measure ℝ) : Prop :=
  IsFiniteMeasure P ∧ IsFiniteMeasure A ∧ P (Icc (0 : ℝ) 1)ᶜ = 0 ∧ A (Icc (0 : ℝ) 1)ᶜ = 0 ∧
    (∀ f : ℝ → ℝ, Continuous f → (∀ x, 0 ≤ f x) → (∃ C, ∀ x, f x ≤ C) →
      ∫ x, f x * (gP (∫ y, ψ x y ∂A) - k * P.real univ) ∂P = 0) ∧
    ∀ f : ℝ → ℝ, Continuous f → (∀ x, 0 ≤ f x) → (∃ C, ∀ x, f x ≤ C) →
      ∫ y, f y * (gA (∫ x, ψ x y ∂P) - h * A.real univ) ∂A = 0

/-- `f : ℝ → ℝ → ℝ` is **Lipschitz on `[0, 1]²`** with respect to both variables. -/
def IsLipschitzOnSquare (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ L : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ x' ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ y' ∈ Icc (0 : ℝ) 1,
    |f x y - f x' y'| ≤ L * (|x - x'| + |y - y'|)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The **traits** `(x₁, …, x_n)` of the first `n` species of a sequence `x` of random traits. -/
def traits (x : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin n → ℝ :=
  fun i => x i ω

/-- The **σ-algebra generated by the traits** of the first `n` plant species and the first `m`
pollinator species. -/
abbrev traitSigma (x y : ℕ → Ω → ℝ) (n m : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => (traits x n ω, traits y m ω)) inferInstance

/-- The **random network** with `n` plant species and `m n` pollinator species built from the
random traits `x`, `y`, the weights `w n`, the competition kernels `k`, `h`: the harvesting weights
`w n ω`, `k i l = k (x i, x l) / n` and `h j l = h (y j, y l) / m n`.

Source: Billiard–Leman–Rey–Tran (2026), equation (2.3) and Section 3. -/
noncomputable def randomNetwork (x y : ℕ → Ω → ℝ) (k h : ℝ → ℝ → ℝ) (m : ℕ → ℕ)
    (w : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin (m n)) ℝ) (n : ℕ) (ω : Ω) : Network n (m n) where
  c := w n ω
  k := fun i l => k (x i ω) (x l ω) / n
  h := fun j l => h (y j ω) (y l ω) / m n

/-- The **assumptions on the random network** of Section 3: the traits `x i` (resp. `y j`) are
independent and take values in `[0, 1]` with the laws `νP` (resp. `νA`); the weights `w n i j`
(the harvesting coefficient `c i j` of the link, `0` without a link) are, conditionally on the
traits, independent, nonnegative and with `(m n + n) w n i j < Kc`, and have the conditional mean
`ϕ (x i, y j) c^{n,m} (x i, y j)` (the link probability times the mean coefficient: Assumptions
1.1 and 1.3 of the source).

Source: Billiard–Leman–Rey–Tran (2026), Assumptions 1.1 and 1.3 and Section 3. -/
structure IsRandomNetwork [StandardBorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (x y : ℕ → Ω → ℝ) (νP νA : Measure ℝ) (ϕ : ℝ → ℝ → ℝ) (cnm : ℕ → ℕ → ℝ → ℝ → ℝ) (Kc : ℝ)
    (m : ℕ → ℕ)
    (w : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin (m n)) ℝ) : Prop where
  /-- The traits of the plants and of the pollinators are random variables. -/
  measurable_traits : (∀ i, Measurable (x i)) ∧ ∀ j, Measurable (y j)
  /-- All the traits are independent. -/
  indep : iIndepFun (Sum.elim x y) μ
  /-- The traits of the plants have the law `νP`, a probability measure on `[0, 1]`. -/
  law_plants : IsProbabilityMeasure νP ∧ νP (Icc (0 : ℝ) 1)ᶜ = 0 ∧ ∀ i, μ.map (x i) = νP
  /-- The traits of the pollinators have the law `νA`, a probability measure on `[0, 1]`. -/
  law_pollinators : IsProbabilityMeasure νA ∧ νA (Icc (0 : ℝ) 1)ᶜ = 0 ∧ ∀ j, μ.map (y j) = νA
  /-- The link probability `ϕ` is Lipschitz with values in `[0, 1]`. -/
  phi : IsLipschitzOnSquare ϕ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ϕ u v ∈ Icc (0 : ℝ) 1
  /-- The weights are nonnegative and `(m n + n) w n i j < Kc` almost surely. -/
  bounded : ∀ᵐ ω ∂μ, ∀ n i j, 0 ≤ w n ω i j ∧ ((m n : ℝ) + n) * w n ω i j < Kc
  /-- The weights are conditionally independent given the traits. -/
  condIndep : ∀ n, ∃ hm : traitSigma x y n (m n) ≤ mΩ,
    iCondIndepFun (traitSigma x y n (m n)) hm
      (fun (ij : Fin n × Fin (m n)) ω => w n ω ij.1 ij.2) μ
  /-- The conditional mean of the weight is `ϕ (x i, y j) c^{n,m} (x i, y j)`. -/
  condMean : ∀ n i j, μ[fun ω => w n ω i j | traitSigma x y n (m n)] =ᵐ[μ]
    fun ω => ϕ (x i ω) (y j ω) * cnm n (m n) (x i ω) (y j ω)

/-- The **measure with density `p`** on `[0, 1]`: `p x dx` on `[0, 1]`. -/
noncomputable def densityMeasure (p : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Icc (0 : ℝ) 1)).withDensity fun x => ENNReal.ofReal (p x)

/-- `(P, A)` is a **solution of the integro-differential system** of the continuum limit with the
growth rates `gP`, `gA`, the competition kernels `k`, `h`, the interaction kernel `ψ = c ϕ` and the
initial densities `p₀`, `a₀`, in the weak form: `P t` and `A t` are finite measures on `[0, 1]`,
continuous in `t` for the weak topology (`t ↦ ∫ f dP t` is continuous for every continuous `f`),
`P 0 = p₀ dx`, `A 0 = a₀ dx`, and for every continuous `f` and every `t`
`∫ f dP t = ∫ f p₀ dx + ∫₀ᵗ ∫ f(x) [gP (∫ ψ(x, y) A s (dy)) - ∫ k(x, x') P s (dx')] P s (dx) ds`
and the analogous equation for `A` with `gA`, `h` and `∫ ψ(x, y) P s (dx)`.

Source: Billiard–Leman–Rey–Tran (2026), equation (3.4). -/
def IsContinuumSolution (gP gA : ℝ → ℝ) (k h ψ : ℝ → ℝ → ℝ) (p₀ a₀ : ℝ → ℝ)
    (P A : ℝ≥0 → Measure ℝ) : Prop :=
  (∀ t, IsFiniteMeasure (P t) ∧ IsFiniteMeasure (A t) ∧ P t (Icc (0 : ℝ) 1)ᶜ = 0 ∧
    A t (Icc (0 : ℝ) 1)ᶜ = 0) ∧
  (∀ f : ℝ → ℝ, Continuous f →
    Continuous (fun t : ℝ≥0 => ∫ x, f x ∂P t) ∧ Continuous (fun t : ℝ≥0 => ∫ x, f x ∂A t)) ∧
  P 0 = densityMeasure p₀ ∧ A 0 = densityMeasure a₀ ∧
  ∀ f : ℝ → ℝ, Continuous f → ∀ t : ℝ≥0,
    ∫ x, f x ∂P t = ∫ x, f x ∂P 0 + ∫ s in (0 : ℝ)..(t : ℝ),
      ∫ x, f x * (gP (∫ y, ψ x y ∂A (Real.toNNReal s)) -
        ∫ x', k x x' ∂P (Real.toNNReal s)) ∂P (Real.toNNReal s) ∧
    ∫ y, f y ∂A t = ∫ y, f y ∂A 0 + ∫ s in (0 : ℝ)..(t : ℝ),
      ∫ y, f y * (gA (∫ x, ψ x y ∂P (Real.toNNReal s)) -
        ∫ y', h y y' ∂A (Real.toNNReal s)) ∂A (Real.toNNReal s)

end Domains.Biology.Ecology.PlantPollinatorNetwork
