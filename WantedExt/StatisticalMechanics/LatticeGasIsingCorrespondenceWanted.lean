/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import MathlibExt.Probability.Configuration.ConfigSpace
public import PhyslibExt.CondensedMatter.IsingModel.Gibbs

/-! # Lattice gas and Ising model correspondence -/

@[expose] public section

open scoped BigOperators

namespace WantedExt.StatisticalMechanics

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
public theorem_wanted latticeGas_ising_correspondence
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

end WantedExt.StatisticalMechanics
