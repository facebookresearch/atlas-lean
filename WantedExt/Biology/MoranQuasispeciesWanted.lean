/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.Quasispecies
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Moran model converges to Eigen's quasispecies equation

The infinite-population limit of the Moran model with replication errors is Eigen's
deterministic quasispecies dynamics.
-/

@[expose] public section

namespace WantedExt.Biology.MoranQuasispeciesWanted

open MeasureTheory Filter Topology

/-- The frequency simplex on `N` genotypes: nonnegative coordinates summing to one. -/
def eigenSimplex (N : ℕ) : Set (Fin N → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- Eigen's quasispecies vector field, `xᵢ' = ∑ₖ fₖ Qₖᵢ xₖ - xᵢ ∑ₖ fₖ xₖ`, where `f`
are the genotype fitnesses and `Qₖᵢ` is the probability that an offspring of genotype `k`
has genotype `i`. A polynomial in `x`, hence defined for all real inputs. -/
def eigenField (N : ℕ) (f : Fin N → ℝ) (Q : Fin N → Fin N → ℝ) (x : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  (∑ k, f k * Q k i * x k) - x i * (∑ k, f k * x k)

/-- `x` solves Eigen's quasispecies system from `x0`: `x 0 = x0` and every coordinate
satisfies the field equation on `[0, ∞)`. -/
def IsEigenSolution (N : ℕ) (f : Fin N → ℝ) (Q : Fin N → Fin N → ℝ)
    (x0 : Fin N → ℝ) (x : ℝ → Fin N → ℝ) : Prop :=
  x 0 = x0 ∧ ∀ t : ℝ, 0 ≤ t → ∀ i : Fin N,
    HasDerivAt (fun s => x s i) (eigenField N f Q (x t) i) t

/-- The Moran replacement move `z - eᵢ + eⱼ`: one `i` individual dies and is replaced by
a `j` individual. For `i ≠ j` this preserves the total population; natural subtraction is
totalized at `z i = 0`. -/
def moranMove (N : ℕ) (z : Fin N → ℕ) (i j : Fin N) : Fin N → ℕ :=
  Function.update (Function.update z i (z i - 1)) j (z j + 1)

/-- The one-step Moran transition probability `p(z, z - eᵢ + eⱼ) =
(zᵢ / m) · (1 / (λ m)) ∑ₖ fₖ Qₖⱼ zₖ` for `i ≠ j`: a uniformly chosen `i` individual dies
and is replaced by the (possibly mutated) offspring of a fitness-proportionally chosen
parent. Real division is totalized at `λ = 0` or `m = 0`. -/
noncomputable def moranTransProb (N : ℕ) (f : Fin N → ℝ) (Q : Fin N → Fin N → ℝ)
    (m : ℕ) (lam : ℝ) (z : Fin N → ℕ) (i j : Fin N) : ℝ :=
  ((z i : ℝ) / (m : ℝ)) * ((1 / (lam * (m : ℝ))) * ∑ k, f k * Q k j * (z k : ℝ))

/-- The history event that the chain followed `past` at times `0, …, n - 1` and is at `z`
at time `n`. -/
def moranPastEvent (N : ℕ) {Ω : Type*} (Z : ℕ → Ω → (Fin N → ℕ)) (n : ℕ)
    (past : Fin n → (Fin N → ℕ)) (z : Fin N → ℕ) : Set Ω :=
  {ω | (∀ k : Fin n, Z k.val ω = past k) ∧ Z n ω = z}

/-- A Moran chain with population size `m`: the process takes values in
`{z : ∑ i, z i = m}`, is measurable at every time, and from any history takes the
one-step transition probabilities `moranTransProb` to the moves `z - eᵢ + eⱼ` (`i ≠ j`),
staying put or making such a move almost surely. The Markov property is stated in joint
form (`P(next ∧ history) = p · P(history)`) so null histories satisfy it vacuously. -/
def IsMoranChain (N : ℕ) {Ω : Type*} [MeasurableSpace Ω] (f : Fin N → ℝ)
    (Q : Fin N → Fin N → ℝ) (m : ℕ) (lam : ℝ) (Z : ℕ → Ω → (Fin N → ℕ))
    (P : Measure Ω) : Prop :=
  (∀ n ω, ∑ i, Z n ω i = m) ∧
  (∀ n, Measurable (Z n)) ∧
  (∀ (n : ℕ) (past : Fin n → (Fin N → ℕ)) (z : Fin N → ℕ) (i j : Fin N),
    i ≠ j →
      P.real ({ω | Z (n + 1) ω = moranMove N z i j} ∩ moranPastEvent N Z n past z) =
        moranTransProb N f Q m lam z i j * P.real (moranPastEvent N Z n past z)) ∧
  (∀ (n : ℕ) (past : Fin n → (Fin N → ℕ)) (z : Fin N → ℕ),
    P.real ({ω | Z (n + 1) ω = z ∨
        ∃ i j : Fin N, i ≠ j ∧ Z (n + 1) ω = moranMove N z i j} ∩
      moranPastEvent N Z n past z) = P.real (moranPastEvent N Z n past z))

/-- Genotype frequencies `z i / m` of a count vector. Real division is totalized at
`m = 0`. -/
noncomputable def scaledCount (N : ℕ) (m : ℕ) (z : Fin N → ℕ) : Fin N → ℝ :=
  fun i => (z i : ℝ) / (m : ℝ)

/-- The event that the rescaled Moran chain at population size `m` deviates from `x` by
more than `δ` somewhere on `[0, T]`, with time measured in units of `λ m` Moran steps:
`δ < sup_{0 ≤ t ≤ T} ‖Z_{⌊λ m t⌋₊} / m - x t‖`, where `‖·‖` is the sup norm on
`Fin N → ℝ`. -/
noncomputable def moranExceedEvent (N : ℕ) {Ω : Type*} (Z : ℕ → Ω → (Fin N → ℕ))
    (x : ℝ → Fin N → ℝ) (m : ℕ) (lam δ T : ℝ) : Set Ω :=
  {ω | δ < sSup ((fun t => ‖scaledCount N m (Z (Nat.floor (lam * (m : ℝ) * t)) ω) - x t‖) ''
    Set.Icc 0 T)}

/-- **Convergence of the Moran model to Eigen's quasispecies model (Dalmau, Theorem 3.1).**
With `N` genotypes of nonnegative fitnesses `f`, a stochastic mutation matrix `Q` and a
constant `λ` dominating the fitnesses, let each `Z m` be a Moran chain with population
size `m`, and let `x` solve Eigen's system from `x0`. If the rescaled initial counts
`Z m 0 / m` converge in probability to `x0`, then for every `δ > 0` and `T > 0` the
probability that the chain rescaled by `m` and run at `⌊λ m t⌋₊` steps deviates from `x`
by more than `δ` anywhere on `[0, T]` tends to zero as `m → ∞`: Eigen's deterministic
dynamics is the infinite-population limit of the Moran model, with time measured in units
of `λ m` Moran steps.

The source's "`Z_0/m → x^0`" is read as convergence in probability, the standard
hypothesis for density-dependent Markov-chain limits; positivity of `λ` (needed for the
time change `⌊λ m t⌋₊` to advance) is the source's standing assumption alongside
`λ ≥ max f`. The chains for all `m` share one probability space; the conclusion involves
only their marginal laws. In the single-peak two-type specialization the limit equation
is the logistic equation whose interior rest point is
`MathlibExt.Biology.Dynamics.Quasispecies.masterEquilibrium`.

Source: J. Dalmau, "Convergence of a Moran model to Eigen's quasispecies model",
arXiv:1404.2133 (2014), Theorem 3.1, https://doi.org/10.48550/arXiv.1404.2133. Published
version: Journal of Theoretical Biology 420 (2017), 36–40,
https://doi.org/10.1016/j.jtbi.2017.02.035; locators refer to the arXiv version. -/
public theorem_wanted tendsto_moran_quasispecies
    {N : ℕ} (f : Fin N → ℝ) (Q : Fin N → Fin N → ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (hQnn : ∀ i j, 0 ≤ Q i j) (hQstoch : ∀ i, ∑ j, Q i j = 1)
    (lam : ℝ) (hlam : ∀ i, f i ≤ lam) (hlampos : 0 < lam)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → ℕ → Ω → (Fin N → ℕ))
    (hchain : ∀ m : ℕ, 0 < m → IsMoranChain N f Q m lam (Z m) P)
    (x0 : Fin N → ℝ) (hx0 : x0 ∈ eigenSimplex N)
    (hinit : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m => P.real {ω | ε < ‖scaledCount N m (Z m 0 ω) - x0‖}) atTop (𝓝 0))
    (x : ℝ → Fin N → ℝ) (hxsol : IsEigenSolution N f Q x0 x)
    (δ : ℝ) (hδ : 0 < δ) (T : ℝ) (hT : 0 < T) :
    Tendsto (fun m => P.real (moranExceedEvent N (Z m) x m lam δ T)) atTop (𝓝 0)

end WantedExt.Biology.MoranQuasispeciesWanted
