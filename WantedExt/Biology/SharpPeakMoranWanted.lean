/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.Quasispecies
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

namespace WantedExt.Biology.SharpPeakMoranWanted

open Filter Topology
open scoped BigOperators ENNReal
open MathlibExt.Biology.Dynamics.Quasispecies

/-- Chromosomes of length `ℓ` over the alphabet `A`. -/
abbrev Chromosome (A : Type*) (ℓ : ℕ) := Fin ℓ → A

/-- Ordered populations of `m` chromosomes. -/
abbrev Population (A : Type*) (ℓ m : ℕ) := Fin m → Chromosome A ℓ

/-- Independent mutation at each locus, uniformly to one of the other letters. -/
noncomputable def mutationMatrix {A : Type*} [Fintype A] [DecidableEq A] {ℓ : ℕ}
    (q : ℝ) (u v : Chromosome A ℓ) : ℝ :=
  ∏ j, if u j = v j then 1 - q else q / (Fintype.card A - 1 : ℝ)

/-- Sharp-peak fitness with master chromosome `w`. -/
noncomputable def fitness {A : Type*} [DecidableEq A] {ℓ : ℕ}
    (σ : ℝ) (w u : Chromosome A ℓ) : ℝ :=
  if u = w then σ else 1

/-- The displayed Moran generator. Dividing it by `m` gives the convention in which
an individual reproduces at its fitness rate and chooses a uniformly random replacement;
this positive time scaling leaves the stationary law unchanged. -/
noncomputable def moranGenerator {A : Type*} [Fintype A] [DecidableEq A] {ℓ m : ℕ}
    (σ q : ℝ) (w : Chromosome A ℓ) (f : Population A ℓ m → ℝ)
    (x : Population A ℓ m) : ℝ :=
  ∑ i, ∑ j, ∑ u : Chromosome A ℓ,
    fitness σ w (x i) * mutationMatrix q (x i) u * (f (Function.update x j u) - f x)

/-- Matrix of the generator, acting on column vectors of observables. -/
noncomputable def rateMatrix {A : Type*} [Fintype A] [DecidableEq A] {ℓ m : ℕ}
    (σ q : ℝ) (w : Chromosome A ℓ) : Matrix (Population A ℓ m) (Population A ℓ m) ℝ :=
  fun x y => moranGenerator σ q w (fun z => if z = y then 1 else 0) x

/-- Continuous-time transition matrix `exp(t L)`. Only `t ≥ 0` is used. -/
noncomputable def continuousTransition {A : Type*} [Fintype A] [DecidableEq A] {ℓ m : ℕ}
    (σ q : ℝ) (w : Chromosome A ℓ) (t : ℝ) :
    Matrix (Population A ℓ m) (Population A ℓ m) ℝ :=
  NormedSpace.exp (t • rateMatrix σ q w)

/-- Uniformization with rate `2 σ m²`; on the source parameter domain this is a
lazy stochastic matrix with the same stationary law as the continuous-time model. -/
noncomputable def discreteTransition {A : Type*} [Fintype A] [DecidableEq A] {ℓ m : ℕ}
    (σ q : ℝ) (w : Chromosome A ℓ) : Matrix (Population A ℓ m) (Population A ℓ m) ℝ :=
  1 + (1 / (2 * σ * (m : ℝ) ^ 2)) • rateMatrix σ q w

/-- Candidate equilibrium weights, defined as the long-time limit of the discrete
chain started from the all-master population. `hasCommonEquilibrium` asserts that these
limits exist, are independent of the starting population, and form the stationary law. -/
noncomputable def equilibriumLaw {A : Type*} [Fintype A] [DecidableEq A] {ℓ m : ℕ}
    (σ q : ℝ) (w : Chromosome A ℓ) (y : Population A ℓ m) : ℝ :=
  limUnder atTop (fun k : ℕ => (discreteTransition σ q w ^ k) (fun _ => w) y)

/-- Normalized nonnegative weights stationary for the specified Moran generator. -/
def IsStationaryLaw {A : Type*} [Fintype A] [DecidableEq A] {ℓ m : ℕ}
    (σ q : ℝ) (w : Chromosome A ℓ) (p : Population A ℓ m → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧
    ∀ y, (∑ x, p x * rateMatrix σ q w x y) = 0

/-- The two time conventions have a common unique stationary probability law, and
expectations of every observable converge to its stationary expectation from every state. -/
def hasCommonEquilibrium {A : Type*} [Fintype A] [DecidableEq A] {ℓ m : ℕ}
    (σ q : ℝ) (w : Chromosome A ℓ) : Prop :=
  IsStationaryLaw (m := m) σ q w (equilibriumLaw σ q w) ∧
  (∀ p : Population A ℓ m → ℝ, IsStationaryLaw σ q w p → p = equilibriumLaw σ q w) ∧
  discreteTransition (m := m) σ q w ∈ Matrix.rowStochastic ℝ (Population A ℓ m) ∧
  (∀ t : ℝ, 0 ≤ t → continuousTransition (m := m) σ q w t ∈
    Matrix.rowStochastic ℝ (Population A ℓ m)) ∧
  (∀ y : Population A ℓ m, (∑ x, equilibriumLaw σ q w x * discreteTransition σ q w x y) =
    equilibriumLaw σ q w y) ∧
  (∀ (f : Population A ℓ m → ℝ) (x : Population A ℓ m),
    Tendsto (fun t : ℝ => ∑ y, continuousTransition σ q w t x y * f y) atTop
      (𝓝 (∑ y, equilibriumLaw σ q w y * f y))) ∧
  (∀ (f : Population A ℓ m → ℝ) (x : Population A ℓ m),
    Tendsto (fun k : ℕ => ∑ y, (discreteTransition σ q w ^ k) x y * f y) atTop
      (𝓝 (∑ y, equilibriumLaw σ q w y * f y)))

/-- Fraction of master chromosomes in a population. -/
noncomputable def masterFraction {A : Type*} [DecidableEq A] {ℓ m : ℕ}
    (w : Chromosome A ℓ) (x : Population A ℓ m) : ℝ :=
  (∑ i, if x i = w then (1 : ℝ) else 0) / m

/-- Stationary master fraction; the long-time expected fraction under
`hasCommonEquilibrium`. -/
noncomputable def master {A : Type*} [Fintype A] [DecidableEq A] {ℓ m : ℕ}
    (σ q : ℝ) (w : Chromosome A ℓ) : ℝ :=
  ∑ x : Population A ℓ m, equilibriumLaw σ q w x * masterFraction w x

/-- Stationary centered second moment; the long-time variance under
`hasCommonEquilibrium`. -/
noncomputable def variance {A : Type*} [Fintype A] [DecidableEq A] {ℓ m : ℕ}
    (σ q : ℝ) (w : Chromosome A ℓ) : ℝ :=
  ∑ x : Population A ℓ m,
    equilibriumLaw σ q w x * (masterFraction w x - master (m := m) σ q w) ^ 2

/-- Cerf's rate function on `a ≥ 0`, with values in the extended nonnegative reals.
For `a ≥ log σ` it is zero. Below that threshold the displayed quotient is used, with
its continuous extension `log(σ - 1) - 1 + 1/(σ - 1)` when `σ(1 - exp(-a)) = 1`.
The definition is total outside the source domain `σ > 1`, `a ≥ 0`. -/
noncomputable def criticalRate (σ a : ℝ) : ℝ≥0∞ :=
  if Real.log σ ≤ a then 0 else
    ENNReal.ofReal (if σ * (1 - Real.exp (-a)) = 1 then
      Real.log (σ - 1) - 1 + 1 / (σ - 1)
    else
      (σ * (1 - Real.exp (-a)) *
          Real.log (σ * (1 - Real.exp (-a)) / (σ - 1)) +
        Real.log (σ * Real.exp (-a))) / (1 - σ * (1 - Real.exp (-a))))

/-- The supercritical phase lies below Eigen's error threshold and has positive
limiting master density. -/
theorem supercritical_density_pos (σ a : ℝ) (α : ℝ≥0∞) (κ : ℕ) (hσ : 1 < σ)
    (hcritical : ENNReal.ofReal (Real.log κ) < α * criticalRate σ a) :
    a < Real.log σ ∧ 0 < masterEquilibrium σ (Real.exp (-a)) := by
  have ha : a < Real.log σ := by
    by_contra h
    simp [criticalRate, not_lt.mp h] at hcritical
  exact ⟨ha, (masterEquilibrium_exp_pos_iff hσ a).mpr ha⟩

/-- **Critical curve of the sharp-peak Moran model (Cerf, Theorem 3.1).**
Fix a finite alphabet with at least two letters and master fitness `σ > 1`. Along any
sequence of positive chromosome lengths and population sizes with `ℓ → ∞`, `m → ∞`,
`q → 0`, `ℓ q → a > 0` and `m/ℓ → α ∈ [0,∞]`, impose
`0 < q < 1 - 1/card A`. The stationary master density tends to zero when
`α φ(a) < log(card A)`, and to `(σ exp(-a) - 1)/(σ - 1)` when the inequality is
reversed. The stationary variance tends to zero in either strict phase. The latter
phase forces `a < log σ` and a positive limiting master density, as also given by
`masterEquilibrium_exp_pos_iff`.

The common-equilibrium clause identifies these stationary moments with the long-time
moments of the continuous-time process and of its uniformized discrete-time chain,
from any initial population. Their identical stationary law makes the same asymptotic
claims apply to both. The displayed generator and its uniformly chosen replacement
convention differ by a positive time scaling only. No assertion is made on the
critical curve `α φ(a) = log(card A)`. At the removable singularity, `φ` is interpreted
by continuous extension.

Source: R. Cerf, "Critical population and error threshold on the sharp peak landscape
for a Moran model", arXiv:1205.3435 (2012), Theorem 3.1,
https://doi.org/10.48550/arXiv.1205.3435; Memoirs of the American Mathematical Society
233(1096) (2014), https://doi.org/10.1090/memo/1096. -/
public theorem_wanted critical_curve {A : Type*} [Fintype A] [DecidableEq A]
    (hκ : 2 ≤ Fintype.card A) (σ : ℝ) (hσ : 1 < σ)
    (ℓ m : ℕ → ℕ) (q : ℕ → ℝ) (w : (n : ℕ) → Chromosome A (ℓ n))
    (hℓpos : ∀ n, 0 < ℓ n) (hmpos : ∀ n, 0 < m n)
    (hq : ∀ n, 0 < q n ∧ q n < 1 - 1 / (Fintype.card A : ℝ))
    (hℓ : Tendsto ℓ atTop atTop) (hm : Tendsto m atTop atTop)
    (hqzero : Tendsto q atTop (𝓝 0)) (a : ℝ) (ha : 0 < a)
    (hmutation : Tendsto (fun n => (ℓ n : ℝ) * q n) atTop (𝓝 a))
    (α : ℝ≥0∞)
    (hratio : Tendsto (fun n => ENNReal.ofReal ((m n : ℝ) / ℓ n)) atTop (𝓝 α)) :
    (∀ n, hasCommonEquilibrium (m := m n) σ (q n) (w n)) ∧
    (α * criticalRate σ a < ENNReal.ofReal (Real.log (Fintype.card A)) →
      Tendsto (fun n => master (m := m n) σ (q n) (w n)) atTop (𝓝 0) ∧
      Tendsto (fun n => variance (m := m n) σ (q n) (w n)) atTop (𝓝 0)) ∧
    (ENNReal.ofReal (Real.log (Fintype.card A)) < α * criticalRate σ a →
      Tendsto (fun n => master (m := m n) σ (q n) (w n)) atTop
        (𝓝 (masterEquilibrium σ (Real.exp (-a)))) ∧
      Tendsto (fun n => variance (m := m n) σ (q n) (w n)) atTop (𝓝 0) ∧
      a < Real.log σ ∧ 0 < masterEquilibrium σ (Real.exp (-a)))

end WantedExt.Biology.SharpPeakMoranWanted
