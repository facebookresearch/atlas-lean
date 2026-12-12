/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import MathlibExt.Probability.Configuration.ConfigSpace
public import PhyslibExt.CondensedMatter.IsingModel.Gibbs

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Lattice gas and Ising model correspondence

The grand-canonical lattice gas on a finite graph, the Ising model with a site-dependent field,
and the change of variables `n_x = (1 + σ_x)/2` that identifies them.

## i. Overview

A configuration `n : StatMech.ConfigSpace V` is read both as a lattice-gas configuration, with
occupation `WantedExt.StatisticalMechanics.occ n x ∈ {0, 1}`, and as an Ising configuration, with
spin `StatMech.Ising.spin n x ∈ {1, -1}`; the change of variables `n_x = (1 + σ_x)/2` is then the
identity. `WantedExt.StatisticalMechanics.occBond`, `WantedExt.StatisticalMechanics.grandWeight`,
`WantedExt.StatisticalMechanics.grandPartition` and `WantedExt.StatisticalMechanics.grandProb`
describe the lattice gas; `WantedExt.StatisticalMechanics.isingHamilGeneral`,
`WantedExt.StatisticalMechanics.isingWeightGeneral`, `WantedExt.StatisticalMechanics.isingZGeneral`
and `WantedExt.StatisticalMechanics.isingProbGeneral` describe the Ising model with coupling `J`
and site-dependent field `h`.

## ii. Key results

- `WantedExt.StatisticalMechanics.latticeGas_ising_correspondence` : on a finite nonempty graph,
  for real coupling and chemical potential and positive inverse temperature, the
  partition-function, probability, expectation and covariance identities; on regular graphs, the
  uniform-field, zero-field, pressure and density formulas, and for nonzero coupling the rescaling
  to the unit-coupling Hamiltonian and partition function

## iii. Table of contents

- A. The lattice gas
- B. The Ising model with a site-dependent field
- C. The change of variables
- D. Probabilities, means and covariances
- E. The uniform field and the correspondence

## iv. References

- T. D. Lee and C. N. Yang, "Statistical Theory of Equations of State and Phase Transitions. II.
  Lattice Gas and Ising Model", Physical Review 87 (1952), 410–419, doi:10.1103/PhysRev.87.410
- D. Arovas, Thermodynamics and Statistical Mechanics, Sec. 7.2, "Fluids, Magnets, and the Ising
  Model"
- L. Susskind, The Theoretical Minimum, Statistical Mechanics (Spring 2013), lecture 10,
  "Liquid-gas phase transition"
-/

@[expose] public section

open scoped BigOperators

namespace WantedExt.StatisticalMechanics

/-! ## A. The lattice gas -/

/-- **Lattice-gas occupation number.** The occupation number `n_x ∈ {0, 1}` of the lattice-gas
configuration `n` at `x`. -/
def occ {V : Type*} (n : StatMech.ConfigSpace V) (x : V) : ℝ :=
  if n x then 1 else 0

/-- **Lattice-gas pair occupation.** The pair occupation `n_x n_y` of an unordered pair
`e = {x, y}`. -/
def occBond {V : Type*} (n : StatMech.ConfigSpace V) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun x y => occ n x * occ n y, fun _ _ => mul_comm _ _⟩ e

/-- **Grand-canonical weight of a lattice gas.** The weight
`exp (β ε ∑_{xy ∈ E(G)} n_x n_y + β μ ∑_x n_x)` at inverse temperature `β`. -/
noncomputable def grandWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β ε μ : ℝ)
    (n : StatMech.ConfigSpace V) : ℝ :=
  Real.exp (β * ε * (∑ e ∈ G.edgeFinset, occBond n e) + β * μ * (∑ x, occ n x))

/-- **Grand partition function of a lattice gas.** The grand partition function `Ξ`, the sum
of the grand-canonical weights. -/
noncomputable def grandPartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β ε μ : ℝ) : ℝ :=
  ∑ n : StatMech.ConfigSpace V, grandWeight G β ε μ n

/-- **Grand-canonical probability of a lattice gas.** The grand-canonical probability of a
lattice-gas configuration. -/
noncomputable def grandProb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β ε μ : ℝ)
    (n : StatMech.ConfigSpace V) : ℝ :=
  grandWeight G β ε μ n / grandPartition G β ε μ

/-! ## B. The Ising model with a site-dependent field -/

/-- **Ising Hamiltonian with a site-dependent field.** The Ising Hamiltonian
`H^Is(σ) = -J ∑_{xy ∈ E(G)} σ_x σ_y - ∑_x h_x σ_x` with coupling `J` and site-dependent
field `h`. -/
def isingHamilGeneral {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ) (h : V → ℝ)
    (s : StatMech.ConfigSpace V) : ℝ :=
  -J * (∑ e ∈ G.edgeFinset, StatMech.Ising.bond s e) -
    ∑ x, h x * StatMech.Ising.spin s x

/-- **Ising Boltzmann weight with a site-dependent field.** The Ising Boltzmann weight
`exp (-β H^Is(σ))` with site-dependent field. -/
noncomputable def isingWeightGeneral {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β J : ℝ) (h : V → ℝ)
    (s : StatMech.ConfigSpace V) : ℝ :=
  Real.exp (-β * isingHamilGeneral G J h s)

/-- **Ising partition function with a site-dependent field.** The Ising partition function
`Z^Is` with site-dependent field. -/
noncomputable def isingZGeneral {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β J : ℝ) (h : V → ℝ) : ℝ :=
  ∑ s : StatMech.ConfigSpace V, isingWeightGeneral G β J h s

/-- **Ising Gibbs probability with a site-dependent field.** The Ising Gibbs probability with
site-dependent field. -/
noncomputable def isingProbGeneral {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β J : ℝ) (h : V → ℝ)
    (s : StatMech.ConfigSpace V) : ℝ :=
  isingWeightGeneral G β J h s / isingZGeneral G β J h

/-! ## C. The change of variables -/

private lemma occ_spin {V : Type*} (s : StatMech.ConfigSpace V) (x : V) :
    occ s x = (1 + StatMech.Ising.spin s x) / 2 := by
  unfold occ StatMech.Ising.spin
  cases s x <;> norm_num

private lemma incidence_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    (∑ e ∈ G.edgeFinset, ∑ x ∈ e.toFinset, f x) = ∑ x, (G.degree x : ℝ) * f x := by
  classical
  calc
    _ = ∑ e ∈ G.edgeFinset, ∑ x : V, if x ∈ e then f x else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.sum_filter]
      congr 1
      ext x
      simp
    _ = ∑ x : V, ∑ e ∈ G.edgeFinset, if x ∈ e then f x else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.sum_filter, ← G.incidenceFinset_eq_filter]
      simp

private lemma occ_bond_expand {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : StatMech.ConfigSpace V)
    (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    occBond s e = (1 + (∑ x ∈ e.toFinset, StatMech.Ising.spin s x) +
      StatMech.Ising.bond s e) / 4 := by
  induction e using Sym2.inductionOn with
  | hf x y =>
    have hxy : x ≠ y := by
      intro h
      subst y
      exact G.not_isDiag_of_mem_edgeFinset he (by simp)
    simp only [occBond, Sym2.lift_mk, StatMech.Ising.bond_mk,
      Sym2.toFinset_mk_eq, Finset.sum_pair hxy, occ_spin]
    ring

private lemma weight_factor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β ε μ : ℝ)
    (s : StatMech.ConfigSpace V) :
    grandWeight G β ε μ s =
      Real.exp (β * (ε * (G.edgeFinset.card : ℝ) / 4 +
        μ * (Fintype.card V : ℝ) / 2)) *
      isingWeightGeneral G β (ε / 4) (fun x => μ / 2 + ε * (G.degree x : ℝ) / 4) s := by
  have hb : (∑ e ∈ G.edgeFinset, occBond s e) =
      ((G.edgeFinset.card : ℝ) + (∑ x, (G.degree x : ℝ) * StatMech.Ising.spin s x) +
        ∑ e ∈ G.edgeFinset, StatMech.Ising.bond s e) / 4 := by
    calc
      _ = ∑ e ∈ G.edgeFinset, (1 + (∑ x ∈ e.toFinset, StatMech.Ising.spin s x) +
          StatMech.Ising.bond s e) / 4 :=
        Finset.sum_congr rfl (fun e he => occ_bond_expand G s e he)
      _ = _ := by
        rw [← Finset.sum_div]
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          incidence_sum]
  have hn : (∑ x, occ s x) =
      ((Fintype.card V : ℝ) + ∑ x, StatMech.Ising.spin s x) / 2 := by
    simp_rw [occ_spin]
    rw [← Finset.sum_div]
    simp [Finset.sum_add_distrib]
  have hh : (∑ x, (μ / 2 + ε * (G.degree x : ℝ) / 4) * StatMech.Ising.spin s x) =
      μ / 2 * (∑ x, StatMech.Ising.spin s x) +
      ε / 4 * ∑ x, (G.degree x : ℝ) * StatMech.Ising.spin s x := by
    calc
      _ = ∑ x, (μ / 2 * StatMech.Ising.spin s x +
          ε / 4 * ((G.degree x : ℝ) * StatMech.Ising.spin s x)) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold grandWeight isingWeightGeneral
  rw [hb, hn, ← Real.exp_add]
  congr 1
  unfold isingHamilGeneral
  rw [hh]
  ring

private lemma partition_factor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β ε μ : ℝ) :
    grandPartition G β ε μ =
      Real.exp (β * (ε * (G.edgeFinset.card : ℝ) / 4 +
        μ * (Fintype.card V : ℝ) / 2)) *
      isingZGeneral G β (ε / 4) (fun x => μ / 2 + ε * (G.degree x : ℝ) / 4) := by
  unfold grandPartition isingZGeneral
  simp_rw [weight_factor]
  rw [Finset.mul_sum]

/-! ## D. Probabilities, means and covariances -/

private lemma general_partition_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β J : ℝ) (h : V → ℝ) :
    0 < isingZGeneral G β J h := by
  unfold isingZGeneral isingWeightGeneral
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private lemma general_prob_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β J : ℝ) (h : V → ℝ) :
    (∑ s : StatMech.ConfigSpace V, isingProbGeneral G β J h s) = 1 := by
  unfold isingProbGeneral
  rw [← Finset.sum_div]
  exact div_self (general_partition_pos G β J h).ne'

private lemma probability_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β ε μ : ℝ)
    (s : StatMech.ConfigSpace V) :
    grandProb G β ε μ s =
      isingProbGeneral G β (ε / 4) (fun x => μ / 2 + ε * (G.degree x : ℝ) / 4) s := by
  unfold grandProb isingProbGeneral
  rw [weight_factor, partition_factor]
  exact mul_div_mul_left _ _ (Real.exp_ne_zero _)

private lemma affine_mean {I : Type*} [Fintype I] (p a : I → ℝ)
    (hp : ∑ i, p i = 1) :
    (∑ i, p i * ((1 + a i) / 2)) = (1 + ∑ i, p i * a i) / 2 := by
  simp_rw [← mul_div_assoc, mul_add, mul_one]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hp]

private lemma affine_pair {I : Type*} [Fintype I] (p a b : I → ℝ)
    (hp : ∑ i, p i = 1) :
    (∑ i, p i * (((1 + a i) / 2) * ((1 + b i) / 2))) =
      (1 + (∑ i, p i * a i) + (∑ i, p i * b i) + ∑ i, p i * (a i * b i)) / 4 := by
  calc
    _ = ∑ i, (p i + p i * a i + p i * b i + p i * (a i * b i)) / 4 :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [← Finset.sum_div]; simp only [Finset.sum_add_distrib, hp]

private lemma mean_occ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β ε μ : ℝ) (x : V) :
    (∑ s : StatMech.ConfigSpace V, grandProb G β ε μ s * occ s x) =
      (1 + ∑ s : StatMech.ConfigSpace V,
        isingProbGeneral G β (ε / 4) (fun y => μ / 2 + ε * (G.degree y : ℝ) / 4) s *
          StatMech.Ising.spin s x) / 2 := by
  simp_rw [probability_eq, occ_spin]
  exact affine_mean _ _ (general_prob_sum G β (ε / 4) _)

private lemma covariance_occ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β ε μ : ℝ) (x y : V) :
    let p := isingProbGeneral G β (ε / 4) (fun z => μ / 2 + ε * (G.degree z : ℝ) / 4)
    (∑ s : StatMech.ConfigSpace V, grandProb G β ε μ s * (occ s x * occ s y)) -
      (∑ s : StatMech.ConfigSpace V, grandProb G β ε μ s * occ s x) *
      (∑ s : StatMech.ConfigSpace V, grandProb G β ε μ s * occ s y) =
    1 / 4 * ((∑ s : StatMech.ConfigSpace V,
      p s * (StatMech.Ising.spin s x * StatMech.Ising.spin s y)) -
      (∑ s : StatMech.ConfigSpace V, p s * StatMech.Ising.spin s x) *
      (∑ s : StatMech.ConfigSpace V, p s * StatMech.Ising.spin s y)) := by
  dsimp only
  simp_rw [probability_eq, occ_spin]
  rw [affine_pair _ _ _ (general_prob_sum G β (ε / 4) _),
    affine_mean _ _ (general_prob_sum G β (ε / 4) _),
    affine_mean _ _ (general_prob_sum G β (ε / 4) _)]
  ring

/-! ## E. The uniform field and the correspondence -/

private lemma uniform_bridge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β J h : ℝ) (hJ : J ≠ 0) :
    (∀ s : StatMech.ConfigSpace V, isingHamilGeneral G J (fun _ => h) s =
      J * StatMech.Ising.hamiltonian G (h / J) s) ∧
    isingZGeneral G β J (fun _ => h) = StatMech.Ising.isingZ G (β * J) (h / J) := by
  have hh (s : StatMech.ConfigSpace V) : isingHamilGeneral G J (fun _ => h) s =
      J * StatMech.Ising.hamiltonian G (h / J) s := by
    unfold isingHamilGeneral StatMech.Ising.hamiltonian
    rw [← Finset.mul_sum]
    field_simp
  refine ⟨hh, ?_⟩
  unfold isingZGeneral StatMech.Ising.isingZ isingWeightGeneral StatMech.Ising.isingWeight
  apply Finset.sum_congr rfl
  intro s hs
  rw [hh]
  congr 1
  ring

/-- A lattice gas of particles with nearest-neighbour attraction on a finite graph is an
Ising model in disguise: writing occupation numbers as `n_x = (1 + σ_x)/2` turns its
grand partition function into an Ising partition function times an explicit factor, with
the chemical potential acting as a magnetic field.

Let `G = (V, E)` be a finite simple graph with `V` nonempty, `d_x` the degree of `x`,
and `ε, μ : ℝ`, `β > 0`. A lattice-gas configuration is `n ∈ {0, 1}^V` with grand
partition function `Ξ = ∑_n exp (β ε ∑_E n_x n_y + β μ ∑_V n_x)`, and for
`σ ∈ {-1, 1}^V` let `H^Is(σ) = -J ∑_E σ_x σ_y - ∑_x h_x σ_x`,
`Z^Is = ∑_σ exp (-β H^Is(σ))`. Both kinds of configuration are
`StatMech.ConfigSpace V = V → Bool`, with occupation `occ` and spin
`StatMech.Ising.spin`; the bijection `n_x = (1 + σ_x)/2` is then the identity.

1. With `J = ε/4`, `h_x = μ/2 + ε d_x/4` and `C = ε |E|/4 + μ |V|/2`,
  `Ξ = exp (β C) * Z^Is`.
2. The grand-canonical lattice-gas measure is the image of the Ising Gibbs measure
  under that bijection, so the probabilities agree and
  `⟨n_x⟩ = (1 + ⟨σ_x⟩)/2` and
  `⟨n_x n_y⟩ - ⟨n_x⟩⟨n_y⟩ = (⟨σ_x σ_y⟩ - ⟨σ_x⟩⟨σ_y⟩)/4`.
3. If `G` is `q`-regular, the field is uniform, `h = μ/2 + qε/4`, vanishing exactly
  at `μ = -qε/2`. The pressure `p = (β|V|)⁻¹ log Ξ` and density
  `ρ = |V|⁻¹ ∑_x ⟨n_x⟩` are `p = εq/8 + μ/2 + (β|V|)⁻¹ log Z^Is` and
  `ρ = (1 + m)/2` with `m` the Ising magnetization per site. When `ε ≠ 0`,
  `H^Is` is `J` times `StatMech.Ising.hamiltonian` in the uniform field `h/J`,
  and `Z^Is` is `StatMech.Ising.isingZ` at inverse temperature `βJ` in field `h/J`.

Sources: T. D. Lee and C. N. Yang, "Statistical Theory of Equations of State and
Phase Transitions. II. Lattice Gas and Ising Model", Physical Review 87 (1952),
410–419, doi:10.1103/PhysRev.87.410; D. Arovas, Thermodynamics and Statistical
Mechanics, Sec. 7.2, "Fluids, Magnets, and the Ising Model"; L. Susskind, The
Theoretical Minimum, Statistical Mechanics (Spring 2013), lecture 10,
"Liquid-gas phase transition". -/
public theorem latticeGas_ising_correspondence
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : Nonempty V) (ε μ β : ℝ) (hβ : 0 < β) :
    let J := ε / 4
    let h : V → ℝ := fun x => μ / 2 + ε * (G.degree x : ℝ) / 4
    let C := ε * (G.edgeFinset.card : ℝ) / 4 + μ * (Fintype.card V : ℝ) / 2
    (grandPartition G β ε μ = Real.exp (β * C) * isingZGeneral G β J h) ∧
    ((∀ s : StatMech.ConfigSpace V, ∀ x : V, occ s x = (1 + StatMech.Ising.spin s x) / 2) ∧
     (∀ n : StatMech.ConfigSpace V, grandProb G β ε μ n = isingProbGeneral G β J h n) ∧
     (∀ x : V, (∑ n : StatMech.ConfigSpace V, grandProb G β ε μ n * occ n x) =
       (1 + ∑ s : StatMech.ConfigSpace V,
         isingProbGeneral G β J h s * StatMech.Ising.spin s x) / 2) ∧
     (∀ x y : V,
       (∑ n : StatMech.ConfigSpace V, grandProb G β ε μ n * (occ n x * occ n y)) -
       (∑ n : StatMech.ConfigSpace V, grandProb G β ε μ n * occ n x) *
       (∑ n : StatMech.ConfigSpace V, grandProb G β ε μ n * occ n y) =
       1 / 4 * ((∑ s : StatMech.ConfigSpace V,
         isingProbGeneral G β J h s * (StatMech.Ising.spin s x * StatMech.Ising.spin s y)) -
         (∑ s : StatMech.ConfigSpace V, isingProbGeneral G β J h s * StatMech.Ising.spin s x) *
         (∑ s : StatMech.ConfigSpace V, isingProbGeneral G β J h s * StatMech.Ising.spin s y)))) ∧
    (∀ q : ℕ, G.IsRegularOfDegree q →
      let hU := μ / 2 + (q : ℝ) * ε / 4
      (∀ x : V, h x = hU) ∧
      (hU = 0 ↔ μ = -(q : ℝ) * ε / 2) ∧
      ((β * (Fintype.card V : ℝ))⁻¹ * Real.log (grandPartition G β ε μ) =
        ε * (q : ℝ) / 8 + μ / 2 +
        (β * (Fintype.card V : ℝ))⁻¹ * Real.log (isingZGeneral G β J h)) ∧
      ((Fintype.card V : ℝ)⁻¹ * ∑ x : V,
          (∑ n : StatMech.ConfigSpace V, grandProb G β ε μ n * occ n x) =
        (1 + (Fintype.card V : ℝ)⁻¹ * ∑ x : V,
          (∑ s : StatMech.ConfigSpace V,
            isingProbGeneral G β J h s * StatMech.Ising.spin s x)) / 2) ∧
      (ε ≠ 0 →
        (∀ s : StatMech.ConfigSpace V, isingHamilGeneral G J (fun _ => hU) s =
          J * StatMech.Ising.hamiltonian G (hU / J) s) ∧
        (isingZGeneral G β J (fun _ => hU) = StatMech.Ising.isingZ G (β * J) (hU / J)) ∧
        (grandPartition G β ε μ = Real.exp (β * C) * StatMech.Ising.isingZ G (β * J) (hU / J))))
    := by
  dsimp only
  refine ⟨partition_factor G β ε μ,
    ⟨occ_spin, probability_eq G β ε μ, mean_occ G β ε μ, covariance_occ G β ε μ⟩, ?_⟩
  intro q hq
  have hfield (x : V) : μ / 2 + ε * (G.degree x : ℝ) / 4 =
      μ / 2 + (q : ℝ) * ε / 4 := by rw [hq x]; ring
  have hN : (Fintype.card V : ℝ) ≠ 0 := by
    let := hV
    exact_mod_cast Fintype.card_ne_zero
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  have he : (Fintype.card V : ℝ) * (q : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    have hn : Fintype.card V * q = 2 * G.edgeFinset.card := by
      have hn := G.sum_degrees_eq_twice_card_edges
      simp_rw [hq.degree_eq] at hn
      simpa using hn
    exact_mod_cast hn
  refine ⟨hfield, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro hz <;> linarith
  · rw [partition_factor,
      Real.log_mul (Real.exp_ne_zero _) (general_partition_pos G β (ε / 4) _).ne',
      Real.log_exp]
    have he' : (G.edgeFinset.card : ℝ) =
        (Fintype.card V : ℝ) * (q : ℝ) / 2 := by linarith
    rw [he']
    field_simp
    ring
  · simp_rw [mean_occ]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp
  · intro hε
    have hJ : ε / 4 ≠ 0 := div_ne_zero hε (by norm_num)
    obtain ⟨hh, hz⟩ := uniform_bridge G β (ε / 4) (μ / 2 + (q : ℝ) * ε / 4) hJ
    refine ⟨hh, hz, ?_⟩
    rw [partition_factor]
    have hf : (fun x => μ / 2 + ε * (G.degree x : ℝ) / 4) =
        (fun _ : V => μ / 2 + (q : ℝ) * ε / 4) := funext hfield
    rw [hf, hz]

end WantedExt.StatisticalMechanics
