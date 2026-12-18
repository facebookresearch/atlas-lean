/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

/-!

# Radial Gibbs data with an extended partition integral

The configurational ensemble of particles interacting through a radial pair potential, in every
finite Euclidean dimension, and a normalized-log operator.

## i. Overview

`WantedExt.StatisticalMechanics.canonicalRadialGibbsWeight` records, in the record
`CanonicalRadialGibbsData`, the pair energy of a radial potential, the Boltzmann weight, the
extended and finite partition integrals over a box, the particle count at a given density and
the normalized-log operator. The declarations keep the full names under which they were stated
with the wanted definition, so their pages stay linked.

## ii. Key results

- `WantedExt.StatisticalMechanics.canonicalRadialGibbsWeight` : the radial Gibbs data.

## iii. Table of contents

- A. Boxes and the radial Gibbs record

## iv. References

- The ATLAS page *Radial Gibbs data with an extended partition integral and a normalized-log
  operator*.

-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace WantedExt.StatisticalMechanics

/-!

## A. Boxes and the radial Gibbs record

-/

/-- For natural numbers $d,N$ and corners $a,b\in\mathbb R^d$, the configuration box is the set of
ordered $N$-tuples $x$ such that $a_k\le x_{ik}\le b_k$ for every particle $i$ and coordinate $k$.
-/
def radialConfigurationBox (d N : ℕ) (a b : EuclideanSpace ℝ (Fin d)) :
    Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i k, x i k ∈ Set.Icc (a k) (b k)}

/-- The Lebesgue volume of the one-particle box. -/
noncomputable def radialBoxVolume (d : ℕ) (a b : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (volume {x : EuclideanSpace ℝ (Fin d) | ∀ k, x k ∈ Set.Icc (a k) (b k)}).toReal

/-- In dimension $d$, these are six functions, with no laws imposed. For a radial potential on
nonnegative distances taking real values or $+\infty$, the energy maps an ordered particle
configuration to a real value or $+\infty$, the weight also takes a real inverse temperature and
returns a real value, and the partition takes the inverse temperature, a particle count and two box
corners and returns a value in $[0,+\infty]$. A second partition has the same arguments for a
real-valued potential and returns a real value. The particle-count function takes a real density and
two box corners and returns a natural number. The normalized-log function takes a real-valued
partition family indexed by a real scale and natural count, a scale-indexed pair of box corners, a
real density, a real denominator family with the same indices and a real coefficient, and returns a
real value. -/
structure CanonicalRadialGibbsData (d : ℕ) where
  energy : (ℝ≥0 → WithTop ℝ) → (N : ℕ) → (Fin N → EuclideanSpace ℝ (Fin d)) → WithTop ℝ
  weight : (ℝ≥0 → WithTop ℝ) → ℝ → (N : ℕ) → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ
  partition : (ℝ≥0 → WithTop ℝ) → ℝ → ℕ →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞
  finitePartition : (ℝ≥0 → ℝ) → ℝ → ℕ →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  particleCount : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℕ
  normalizedLogLimit : (ℝ → ℕ → ℝ) →
    (ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ →
    (ℝ → ℕ → ℝ) → ℝ → ℝ

attribute [nolint docBlame] CanonicalRadialGibbsData.energy CanonicalRadialGibbsData.weight
  CanonicalRadialGibbsData.partition CanonicalRadialGibbsData.finitePartition
  CanonicalRadialGibbsData.particleCount CanonicalRadialGibbsData.normalizedLogLimit

/-- The one-particle box with corners `0` and `(L, …, L)` has volume `L ^ d` for `L ≥ 0`. -/
private lemma radialBoxVolume_cube (d : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    radialBoxVolume d 0 (WithLp.toLp 2 (fun _ : Fin d => L)) = L ^ d := by
  have hset : {x : EuclideanSpace ℝ (Fin d) |
      ∀ k, x k ∈ Set.Icc ((0 : EuclideanSpace ℝ (Fin d)) k)
        ((WithLp.toLp 2 (fun _ : Fin d => L) : EuclideanSpace ℝ (Fin d)) k)} =
      (WithLp.ofLp ⁻¹' (Set.univ.pi fun _ : Fin d => Set.Icc (0 : ℝ) L) :
        Set (EuclideanSpace ℝ (Fin d))) := by
    ext x
    simp [Pi.le_def, forall_and]
  rw [radialBoxVolume, hset,
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
    volume_pi_pi]
  simp [Real.volume_Icc, hL]

/-- **Radial Gibbs data with an extended partition integral and a normalized-log operator.** Supply
the configurational ensemble in every finite Euclidean dimension $d$. Its configurations are ordered
position tuples with product Lebesgue measure; its energy is the sum, over unordered pairs of
distinct labels, of the radial potential at their Euclidean distance. For positive inverse
temperature $\beta$ the weight is $\exp(-\beta E)$ at finite energy $E$ and zero at positive
infinite energy. If the potential is $+\infty$ at every radius strictly below a nonnegative radius
$r$, then at positive inverse temperature any configuration with two distinct labels at distance
strictly less than $r$ has zero weight. The partition integral over $N$ particles has the factor
$1/N!$ and includes no momentum variables.

The extended partition is a nonnegative Lebesgue integral, so it may be infinite. The finite
potential variant also records the source's real integral. Its potential is defined on all
nonnegative distances, including zero: lifting a finite potential does not introduce a collision
exception. In dimension three its coordinate cube of side length $L$ is $[0,L]^3$.

Particle counts are the natural floor of density times box volume. `normalizedLogLimit` records
limits of $c\log Z/A$ for a partition family $Z$, with the endpoint's coefficient `c` and
denominator `A` left explicit. For a cube of nonnegative side length $L$, take the corners $0$ and
$(L,\dots,L)\in\mathbb R^d$; the volume denominator is $L^d$, and the particle denominator is `N`.
For free energy the coefficient is $-1/\beta$; this parameterization also retains other endpoint
coefficients. `limUnder` records a limiting function without asserting that a thermodynamic limit
exists. The finite-potential formulas hold for every real-valued potential, hence in particular for
bounded potentials.

Sources: the definitions in `ComparatorChallenges/ContinuumTransition.lean`, lines 10–45,
`ComparatorChallenges/RadialDensityInterval.lean`, lines 12–55, and
`ComparatorChallenges/RadialTransition.lean`, lines 12–55, in
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean . -/
noncomputable def canonicalRadialGibbsWeight :
    { M : (d : ℕ) → CanonicalRadialGibbsData d //
      (∀ (d : ℕ) (φ : ℝ≥0 → WithTop ℝ) (N : ℕ)
          (x : Fin N → EuclideanSpace ℝ (Fin d)),
        (M d).energy φ N x =
          ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), φ (nndist (x i) (x j))) ∧
      (∀ (d : ℕ) (φ : ℝ≥0 → WithTop ℝ) (β : ℝ), 0 < β →
        ∀ (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d)),
          (M d).weight φ β N x =
            match (M d).energy φ N x with
            | ⊤ => 0
            | (e : ℝ) => Real.exp (-β * e)) ∧
      (∀ (d : ℕ) (φ : ℝ≥0 → WithTop ℝ) (β : ℝ), 0 < β →
        ∀ (N : ℕ) (a b : EuclideanSpace ℝ (Fin d)),
          (M d).partition φ β N a b =
            (∫⁻ x in radialConfigurationBox d N a b,
              ENNReal.ofReal ((M d).weight φ β N x) ∂volume) / (N.factorial : ℝ≥0∞)) ∧
      (∀ (d : ℕ) (φ : ℝ≥0 → WithTop ℝ) (r : ℝ≥0),
        (∀ s < r, φ s = ⊤) → ∀ (β : ℝ), 0 < β →
        ∀ (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d)),
          (∃ i j : Fin N, i < j ∧ nndist (x i) (x j) < r) →
            (M d).weight φ β N x = 0) ∧
      (∀ (d : ℕ) (v : ℝ≥0 → ℝ) (N : ℕ)
          (x : Fin N → EuclideanSpace ℝ (Fin d)),
        (M d).energy (fun r => (v r : WithTop ℝ)) N x =
          ((∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            v (nndist (x i) (x j)) : ℝ) : WithTop ℝ)) ∧
      (∀ (d : ℕ) (v : ℝ≥0 → ℝ) (β : ℝ), 0 < β →
        ∀ (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d)),
          (M d).weight (fun r => (v r : WithTop ℝ)) β N x =
            Real.exp (-β *
              ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
                v (nndist (x i) (x j)))) ∧
      (∀ (d : ℕ) (v : ℝ≥0 → ℝ) (β : ℝ), 0 < β →
        ∀ (N : ℕ) (a b : EuclideanSpace ℝ (Fin d)),
          (M d).finitePartition v β N a b =
            (∫ x in radialConfigurationBox d N a b,
              Real.exp (-β *
                ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
                  v (nndist (x i) (x j))) ∂volume) / (N.factorial : ℝ)) ∧
      (∀ (d : ℕ) (ρ : ℝ) (a b : EuclideanSpace ℝ (Fin d)),
        (M d).particleCount ρ a b = ⌊ρ * radialBoxVolume d a b⌋₊) ∧
      (∀ (d : ℕ) (ρ L : ℝ), 0 ≤ L →
        (M d).particleCount ρ 0 (WithLp.toLp 2 (fun _ : Fin d => L)) = ⌊ρ * L ^ d⌋₊) ∧
      (∀ (d : ℕ) (Z : ℝ → ℕ → ℝ)
          (B : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
          (ρ : ℝ) (A : ℝ → ℕ → ℝ) (c : ℝ),
        (M d).normalizedLogLimit Z B ρ A c =
          (atTop : Filter ℝ).limUnder (fun L =>
            let N := (M d).particleCount ρ (B L).1 (B L).2
            c * Real.log (Z L N) / A L N)) } :=
  let energy := fun (d : ℕ) (φ : ℝ≥0 → WithTop ℝ) (N : ℕ)
      (x : Fin N → EuclideanSpace ℝ (Fin d)) =>
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), φ (nndist (x i) (x j))
  let weight := fun (d : ℕ) (φ : ℝ≥0 → WithTop ℝ) (β : ℝ) (N : ℕ)
      (x : Fin N → EuclideanSpace ℝ (Fin d)) =>
    match energy d φ N x with
    | ⊤ => 0
    | (e : ℝ) => Real.exp (-β * e)
  let count := fun (d : ℕ) (ρ : ℝ) (a b : EuclideanSpace ℝ (Fin d)) =>
    ⌊ρ * radialBoxVolume d a b⌋₊
  have henergy : ∀ (d : ℕ) (v : ℝ≥0 → ℝ) (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d)),
      energy d (fun r => (v r : WithTop ℝ)) N x =
        ((∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          v (nndist (x i) (x j)) : ℝ) : WithTop ℝ) := by
    intro d v N x
    simp only [energy, WithTop.coe_sum]
  ⟨fun d =>
    { energy := energy d
      weight := weight d
      partition := fun φ β N a b =>
        (∫⁻ x in radialConfigurationBox d N a b,
          ENNReal.ofReal (weight d φ β N x) ∂volume) / (N.factorial : ℝ≥0∞)
      finitePartition := fun v β N a b =>
        (∫ x in radialConfigurationBox d N a b,
          Real.exp (-β *
            ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
              v (nndist (x i) (x j))) ∂volume) / (N.factorial : ℝ)
      particleCount := count d
      normalizedLogLimit := fun Z B ρ A c =>
        (atTop : Filter ℝ).limUnder (fun L =>
          let N := count d ρ (B L).1 (B L).2
          c * Real.log (Z L N) / A L N) },
    fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl,
    fun d φ r hr β _ N x ⟨i, j, hij, hdist⟩ => by
      have htop : energy d φ N x = ⊤ :=
        WithTop.sum_eq_top.2 ⟨i, Finset.mem_univ _,
          WithTop.sum_eq_top.2 ⟨j, by simpa using hij, hr _ hdist⟩⟩
      change (match energy d φ N x with
        | ⊤ => 0
        | (e : ℝ) => Real.exp (-β * e)) = 0
      rw [htop],
    henergy,
    fun d v β _ N x => by
      change (match energy d (fun r => (v r : WithTop ℝ)) N x with
        | ⊤ => 0
        | (e : ℝ) => Real.exp (-β * e)) = _
      rw [henergy],
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun d ρ L hL => by
      change ⌊ρ * radialBoxVolume d 0 (WithLp.toLp 2 (fun _ : Fin d => L))⌋₊ = _
      rw [radialBoxVolume_cube d hL],
    fun _ _ _ _ _ _ => rfl⟩

end WantedExt.StatisticalMechanics
