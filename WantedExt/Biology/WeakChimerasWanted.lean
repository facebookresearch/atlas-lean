/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.Dynamics.Flow
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Connected.Basic

/-! # Weak chimeras and isotropy of angular frequencies -/

@[expose] public section

namespace WantedExt.Biology.WeakChimerasWanted

open Filter MeasureTheory
open scoped Topology Pointwise

/-- Configurations of $n$ oscillators: $n$-tuples of nonzero complex numbers,
$(\mathbb{C} \setminus \{0\})^n$. -/
abbrev OscillatorState (n : ℕ) := Fin n → {z : ℂ // z ≠ 0}

/-- The configuration $z$ has angular frequency vector $\omega$ for the vector field $F$ and the
flow $\varphi$ when, for every coordinate $k$, $t \mapsto \operatorname{Im} F_k(\varphi_t z)$ is
integrable on $[0, T]$ for every $T > 0$ and
$\frac{1}{T} \int_0^T \operatorname{Im} F_k(\varphi_t z) \, dt \to \omega_k$ as $T \to \infty$.
Bick (2017), eq. (14), defines it along solutions of $\dot z_k = z_k F_k(z)$. -/
def HasAngularFrequency {n : ℕ} (F : OscillatorState n → Fin n → ℂ)
    (ϕ : Flow ℝ (OscillatorState n)) (z : OscillatorState n) (ω : Fin n → ℝ) : Prop :=
  (∀ (k : Fin n) (T : ℝ), 0 < T →
    IntervalIntegrable (fun t => (F (ϕ t z) k).im) volume 0 T) ∧
  ∀ k : Fin n,
    Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, (F (ϕ t z) k).im) / T)
      atTop (𝓝 (ω k))

/-- Chain recurrence of a set $A$: for every point $z$ of $A$, every $\varepsilon > 0$ and every
$T > 0$, there is a closed chain in $A$ through $z$ with jumps below $\varepsilon$ and legs of
duration at least $T$. -/
def IsChainRecurrent {n : ℕ} (ϕ : Flow ℝ (OscillatorState n))
    (A : Set (OscillatorState n)) : Prop :=
  ∀ z ∈ A, ∀ ε : ℝ, 0 < ε → ∀ T : ℝ, 0 < T →
    ∃ m : ℕ, 0 < m ∧ ∃ (x : ℕ → OscillatorState n) (τ : ℕ → ℝ),
      x 0 = z ∧ x m = z ∧ (∀ j ≤ m, x j ∈ A) ∧
      ∀ j < m, T ≤ τ j ∧ dist (ϕ (τ j) (x j)) (x (j + 1)) < ε

/-- The instantaneous symmetry group $T(A)$: the elements of $\Gamma$ fixing every configuration
in $A$ under the coordinate-permutation action. -/
def instantaneousSymmetry {n : ℕ} (Γ : Subgroup (Equiv.Perm (Fin n)))
    (A : Set (OscillatorState n)) : Subgroup Γ :=
  letI : MulAction Γ (OscillatorState n) := arrowAction
  fixingSubgroup Γ A

/-- The setwise symmetry group `Σ(A)`, preserving `A` under coordinate permutations. -/
def setwiseSymmetry {n : ℕ} (Γ : Subgroup (Equiv.Perm (Fin n)))
    (A : Set (OscillatorState n)) : Subgroup Γ :=
  letI : MulAction Γ (OscillatorState n) := arrowAction
  MulAction.stabilizer Γ A

/-- The angular frequency vector $\Omega(A) = \int_A \operatorname{Im} F \, d\mu$. Bick (2017,
Section 3.1) defines $\Omega(A)$ for a compact invariant set $A$ carrying a unique ergodic
invariant probability measure $\mu$; here $A$ and $\mu$ are arbitrary and the integral is $0$
when $\operatorname{Im} F$ is not $\mu$-integrable on $A$. -/
noncomputable def averageFrequency {n : ℕ} (F : OscillatorState n → Fin n → ℂ)
    (A : Set (OscillatorState n)) (μ : Measure (OscillatorState n)) : Fin n → ℝ :=
  ∫ z in A, (fun k => (F z k).im) ∂μ

/-- An invariant probability measure on `A`, represented by an ambient measure concentrated
on `A` and preserved by every real-time flow map. -/
def IsInvariantProbabilityOn {n : ℕ} (ϕ : Flow ℝ (OscillatorState n))
    (A : Set (OscillatorState n)) (μ : Measure (OscillatorState n)) : Prop :=
  IsProbabilityMeasure μ ∧ μ Aᶜ = 0 ∧ ∀ t : ℝ, MeasurePreserving (ϕ t) μ μ

/-- Unique ergodicity on `A`: the invariant probability measure is ergodic for the whole
real-time action and is the only invariant probability measure concentrated on `A`. -/
def IsUniqueErgodicInvariantProbabilityOn {n : ℕ} (ϕ : Flow ℝ (OscillatorState n))
    (A : Set (OscillatorState n)) (μ : Measure (OscillatorState n)) : Prop :=
  letI : AddAction ℝ (OscillatorState n) := ϕ.toAddAction
  IsInvariantProbabilityOn ϕ A μ ∧ ErgodicVAdd ℝ (OscillatorState n) μ ∧
    ∀ ν : Measure (OscillatorState n), IsInvariantProbabilityOn ϕ A ν → ν = μ

/-- The weak-chimera predicate and its symmetry properties for a transitive permutation group
of a positive number of oscillators. The continuous equivariant vector field and equivariant
flow satisfy `żₖ = zₖ Fₖ(z)`; flow equivariance records the symmetry of the well-defined dynamics
provided by the source's smooth vector field.

A weak chimera is compact, connected (including nonempty), chain-recurrent and invariant.
Its frequency isotropy is constrained only at points where the angular frequency vector exists:
for every such vector, the stabilizer is strictly between the identity subgroup and the whole
group. This plays the role of the source's convention of evaluating averages at quasi-regular
points (Bick 2017, Section 2.3). Convergence at every point is not
required. Continuity of `F` supplies continuous observables on the compact invariant set.

For a compact invariant set carrying a unique ergodic invariant probability measure, the
instantaneous and setwise symmetries satisfy
`⊥ ≤ T(A) ≤ Σ(A) ≤ Γ_{Ω(A)} ≤ ⊤`, where `Ω(A) = ∫_A Im F dμ`. Probability normalization makes
the source's finite invariant measure convention explicit; ergodicity is for the whole flow.
Every group translate of a weak chimera is a weak chimera. Along a trajectory with an existing
frequency vector, an upper bound `M > 0` on one coordinate's accumulated winding and a lower
bound `R T`, `R > 0`, on a distinct coordinate's winding, for every `T > 0`, force its frequency
stabilizer to be proper. The winding bounds are imposed only at positive times.

Source: C. Bick, "Isotropy of Angular Frequencies and Weak Chimeras with Broken Symmetry",
Journal of Nonlinear Science (2017), Section 3, Equations (11)–(15), Definitions 2–3,
Propositions 2–3, https://doi.org/10.1007/s00332-016-9345-2. -/
public def_wanted weakChimera (n : ℕ) (hn : 0 < n) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hTransitive : ∀ i j : Fin n, ∃ γ : Γ, (γ : Equiv.Perm (Fin n)) i = j)
    (F : OscillatorState n → Fin n → ℂ) (hContinuous : Continuous F)
    (ϕ : Flow ℝ (OscillatorState n))
    (hEquivariant : ∀ (γ : Γ) (z : OscillatorState n),
      F (z ∘ (γ : Equiv.Perm (Fin n)).symm) =
        F z ∘ (γ : Equiv.Perm (Fin n)).symm)
    (hFlowEquivariant : ∀ (γ : Γ) (t : ℝ) (z : OscillatorState n),
      ϕ t (z ∘ (γ : Equiv.Perm (Fin n)).symm) =
        (ϕ t z) ∘ (γ : Equiv.Perm (Fin n)).symm)
    (hDynamics : ∀ (z : OscillatorState n) (k : Fin n) (t : ℝ),
      HasDerivAt (fun s : ℝ => (ϕ s z k : ℂ))
        ((ϕ t z k : ℂ) * F (ϕ t z) k) t) :
    letI : MulAction Γ (OscillatorState n) := arrowAction
    letI : MulAction Γ (Fin n → ℝ) := arrowAction
    {P : Set (OscillatorState n) → Prop //
      (∀ A, P A ↔
        IsCompact A ∧ IsConnected A ∧ IsChainRecurrent ϕ A ∧ IsInvariant ϕ A ∧
          ∀ z ∈ A, ∀ ω : Fin n → ℝ, HasAngularFrequency F ϕ z ω →
            ⊥ < MulAction.stabilizer Γ ω ∧ MulAction.stabilizer Γ ω < ⊤) ∧
      (∀ (A : Set (OscillatorState n)) (μ : Measure (OscillatorState n)),
        IsCompact A → IsInvariant ϕ A → IsUniqueErgodicInvariantProbabilityOn ϕ A μ →
          ⊥ ≤ instantaneousSymmetry Γ A ∧
          instantaneousSymmetry Γ A ≤ setwiseSymmetry Γ A ∧
          setwiseSymmetry Γ A ≤ MulAction.stabilizer Γ (averageFrequency F A μ) ∧
          MulAction.stabilizer Γ (averageFrequency F A μ) ≤ ⊤) ∧
      (∀ (A : Set (OscillatorState n)) (γ : Γ), P A → P (γ • A)) ∧
      (∀ (z : OscillatorState n) (ω : Fin n → ℝ) (j ℓ : Fin n) (M R : ℝ),
        HasAngularFrequency F ϕ z ω → j ≠ ℓ → 0 < M → 0 < R →
        (∀ T : ℝ, 0 < T → (∫ t in (0 : ℝ)..T, (F (ϕ t z) ℓ).im) < M) →
        (∀ T : ℝ, 0 < T → R * T < (∫ t in (0 : ℝ)..T, (F (ϕ t z) j).im)) →
          MulAction.stabilizer Γ ω ≠ ⊤)}

end WantedExt.Biology.WeakChimerasWanted
