/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Domains.Chemistry.StabilityOfMatter.CoulombHamiltonian

/-! # Lieb–Lebowitz thermodynamic limit of quantum Coulomb matter -/

@[expose] public section

namespace WantedExt.Chemistry.StabilityOfMatter

open Domains.Chemistry.StabilityOfMatter

open Filter Topology

/-- The ground state energy $E(\Lambda, n)$ of neutral Coulomb matter in the open ball
$\Lambda = \{y \in \mathbb{R}^3 : |y - c| < r\}$, in Hartree atomic units: $n$ nuclei of
charge $Z$ and mass $M$ and $N = nZ$ electrons, all mobile, with every Coulomb pair interacting
and no constant term. It is the greatest lower bound of the energies of the normalized smooth
functions compactly supported in $\Lambda^{N + n}$ (Dirichlet conditions) that are
antisymmetric under the joint exchange of the positions and spin labels of two electrons and
symmetric (if the nuclei are bosons) or antisymmetric (if they are fermions) under such an
exchange of two nuclei. The electrons have $q$ spin states and the nuclei $q_N$; both take spin
labels in $\{1, \dots, \max(q, q_N)\}$, and the functions vanish unless every electron label is
at most $q$ and every nuclear label at most $q_N$.

Source: derived here. -/
def IsCoulombMatterGroundEnergy (q Z : ℕ) (M : ℝ) (qN : ℕ) (nucFermionic : Bool)
    (c : Fin 3 → ℝ) (r : ℝ) (n : ℕ) (E : ℝ) : Prop :=
  IsGroundStateEnergy
    (fun φ : SpinWaveFn (n * Z + n) (max q qN) => IsSmoothCompactWave φ ∧
      (∀ σ, tsupport (φ σ) ⊆ {x | ∀ i, euclidDist3 (x i) c < r}) ∧
      (∀ σ x, (∃ i, (Fin.append (fun _ : Fin (n * Z) => q) (fun _ : Fin n => qN) i) ≤ (σ i : ℕ)) →
        φ σ x = 0) ∧
      IsExchangeSymmetric (Fin.append (fun _ : Fin (n * Z) => true) (fun _ : Fin n => false))
        (fun b => b || nucFermionic) φ)
    (moleculeAction (n * Z) n (fun _ => M) (fun _ => (Z : ℝ))) E

/-- **Thermodynamic limit of Coulomb matter.** Hartree atomic units. Fix $q \ge 1$ electron spin
states, a nuclear charge $Z \in \{1, 2, 3, \dots\}$, a nuclear mass $M > 0$, and nuclei that are
bosons or fermions with $q_N \ge 1$ spin states. There is a function $e$, convex on
$(0, \infty)$, with the following property. Let $\rho > 0$, let $\Lambda_j$ be open balls in
$\mathbb{R}^3$ with radii $r_j > 0$, $r_j \to \infty$, and let $n_j$ be natural numbers with
$n_j / |\Lambda_j| \to \rho$, where $|\Lambda_j| = \frac43 \pi r_j^3$. Then each ground state
energy $E(\Lambda_j, n_j)$ of neutral Coulomb matter with $n_j$ nuclei in $\Lambda_j$ is a real
number, and $E(\Lambda_j, n_j) / |\Lambda_j| \to e(\rho)$.

Sources: E. H. Lieb and J. L. Lebowitz, The constitution of matter: Existence of thermodynamics
for systems composed of electrons and nuclei, Adv. Math. 9 (1972), 316–398 (not read;
unverified), https://doi.org/10.1016/0001-8708(72)90023-0; E. H. Lieb and R. Seiringer, The
Stability of Matter in Quantum Mechanics, Cambridge University Press, 2009, Chapter 14,
pp. 247–275 (not read; unverified), https://doi.org/10.1017/cbo9780511819681. -/
public theorem_wanted liebLebowitz_thermodynamicLimit :
    ∀ (q Z : ℕ) (M : ℝ) (qN : ℕ) (nucFermionic : Bool), 1 ≤ q → 1 ≤ Z → 0 < M → 1 ≤ qN →
      ∃ e : ℝ → ℝ, ConvexOn ℝ (Set.Ioi 0) e ∧ ∀ ρ : ℝ, 0 < ρ →
        ∀ (c : ℕ → Fin 3 → ℝ) (r : ℕ → ℝ) (n : ℕ → ℕ), (∀ j, 0 < r j) →
          Tendsto r atTop atTop →
          Tendsto (fun j => (n j : ℝ) / (4 / 3 * Real.pi * r j ^ 3)) atTop (𝓝 ρ) →
          ∃ E : ℕ → ℝ,
            (∀ j, IsCoulombMatterGroundEnergy q Z M qN nucFermionic (c j) (r j) (n j) (E j)) ∧
            Tendsto (fun j => E j / (4 / 3 * Real.pi * r j ^ 3)) atTop (𝓝 (e ρ))

end WantedExt.Chemistry.StabilityOfMatter
