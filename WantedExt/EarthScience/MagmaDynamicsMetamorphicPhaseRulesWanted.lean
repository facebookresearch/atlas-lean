/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Magma dynamics and metamorphic phase rules

Formal target statements for two foundational results in mathematical petrology
and melt migration:

1. **McKenzie compaction length and magma solitary waves** (McKenzie 1984;
   Scott and Stevenson 1984; Barcilon and Richter 1986): dispersion of linear
   porosity waves, existence and uniqueness (up to translation) of traveling
   solitary porosity waves for permeability exponent `n > 1` and amplitude
   `A > 1`, and the closed-form implicit profile for `n = 3`.
2. **Schreinemakers's metamorphic phase-diagram rule** (Schreinemakers
   1915–1925; Zen 1966; Spear 1993): reaction-space dimension `2`, unique
   phase-absent univariant reactions, distinct Clapeyron tangent lines,
   stable/metastable half-curves, and the Morey–Schreinemakers sector-angle
   bound `< π` around a nondegenerate invariant point of `c` components and
   `c + 2` phases.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set

namespace WantedExt.EarthScience.MagmaDynamicsMetamorphicPhaseRulesWanted

noncomputable section

/-- **McKenzie compaction length.** The characteristic length
$\delta_c = \sqrt{k_0 (\zeta + 4\eta/3) / \mu}$. -/
def compactionLength (k₀ ζ η μ : ℝ) : ℝ :=
  Real.sqrt (k₀ * (ζ + (4 / 3 : ℝ) * η) / μ)

/-- **Percolation velocity.** The characteristic percolation velocity
$w_0 = k_0 \Delta\rho\, g / (\mu \phi_0)$. -/
def percolationSpeed (k₀ Δρ g μ φ₀ : ℝ) : ℝ :=
  k₀ * Δρ * g / (μ * φ₀)

/-- **Solitary-wave potential.** The potential integral
$V(c, n, f) = \int_1^f \frac{c (s - 1) - (s^n - 1)}{c s^n}\,ds$ governing traveling solitary
porosity waves $\frac{1}{2} (f')^2 = V(c, n, f)$ of the one-dimensional magma equation. -/
def magmaWavePotential (c n f : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..f, (c * (s - 1) - (s ^ n - 1)) / (c * s ^ n)

/-- **Implicit cubic-permeability soliton profile.** The coordinate formula $|\xi| = \Xi_A(f)$
for the $n = 3$ magma solitary-wave profile with amplitude $A > 1$ and $1 < f \le A$, where
$\Xi_A(f) = \sqrt{A + 1/2}\, (2 r + \frac{1}{q} \ln \frac{q + r}{q - r})$ with $r = \sqrt{A - f}$
and $q = \sqrt{A - 1}$. -/
def magmaSolitonN3Coord (A f : ℝ) : ℝ :=
  Real.sqrt (A + (1 / 2 : ℝ)) *
    (2 * Real.sqrt (A - f) +
      (1 / Real.sqrt (A - 1)) *
        Real.log ((Real.sqrt (A - 1) + Real.sqrt (A - f)) /
          (Real.sqrt (A - 1) - Real.sqrt (A - f))))

/-- **McKenzie compaction length and magma solitary waves.**
For permeability exponent $n > 1$:
1. A plane-wave perturbation $\psi(z, t) = \cos(\kappa z - \omega t)$ satisfies the linearized magma
   PDE $\partial_t \psi + n \partial_z \psi - \partial_z^2 \partial_t \psi = 0$ identically in
   $(z, t)$ if and only if $\omega = n \kappa / (1 + \kappa^2)$.
2. For every amplitude $A > 1$, there exist a unique wave speed $c > n$ satisfying
   $\int_1^A (c (s - 1) - (s^n - 1)) / s^n\,ds = 0$ and a unique even $C^2$ traveling wave profile
   $f : \mathbb{R} \to \mathbb{R}$ with peak $f(0) = A$, range $1 < f(\xi) \le A$, exponential decay
   $f(\xi) \to 1$ as $|\xi| \to \infty$, and first integral
   $\frac{1}{2} f'(\xi)^2 = V(c, n, f(\xi))$, where $V$ is the solitary-wave potential.
3. When $n = 3$, $c = 2A + 1$ and $|\xi| = \Xi_A(f(\xi))$ whenever $1 < f(\xi) < A$, where $\Xi_A$
   is the implicit cubic-permeability profile.

Sources: D. McKenzie, *The generation and compaction of partially molten rock*,
Journal of Petrology 25 (1984); D. R. Scott and D. J. Stevenson, *Magma
solitons*, Geophysical Research Letters 11 (1984); V. Barcilon and F. M.
Richter, *Nonlinear waves in compacting media*, Journal of Fluid Mechanics 164
(1986). -/
public theorem_wanted mckenzie_magma_compaction_solitary_waves
    (n A : ℝ) (hn : 1 < n) (hA : 1 < A) :
    (∀ κ ω : ℝ,
      (∀ z t : ℝ,
        deriv (fun τ => Real.cos (κ * z - ω * τ)) t +
          n * deriv (fun ζ => Real.cos (κ * ζ - ω * t)) z -
          deriv (fun ζ => deriv (fun ζ' =>
            deriv (fun τ => Real.cos (κ * ζ' - ω * τ)) t) ζ) z = 0) ↔
      ω = n * κ / (1 + κ ^ 2)) ∧
    (∃! c : ℝ, n < c ∧
      (∫ s in (1 : ℝ)..A, (c * (s - 1) - (s ^ n - 1)) / s ^ n) = 0 ∧
      ∃! f : ℝ → ℝ,
        ContDiff ℝ 2 f ∧
        f 0 = A ∧
        (∀ ξ : ℝ, f (-ξ) = f ξ) ∧
        (∀ ξ : ℝ, 1 < f ξ ∧ f ξ ≤ A) ∧
        (∃ α > 0, ∃ C > 0, ∀ ξ : ℝ, |f ξ - 1| ≤ C * Real.exp (-α * |ξ|)) ∧
        (∀ ξ : ℝ, (1 / 2 : ℝ) * (deriv f ξ) ^ 2 = magmaWavePotential c n (f ξ)) ∧
        (n = 3 →
          c = 2 * A + 1 ∧
          ∀ ξ : ℝ, 1 < f ξ → f ξ < A → |ξ| = magmaSolitonN3Coord A (f ξ)))

/-- **Stoichiometric reaction space.** The space
$\mathcal{R} = \{\nu \in \mathbb{R}^{c+2} : \sum_k \nu_k x_k = 0\}$ for $c + 2$ phases of fixed
compositions $x_k \in \mathbb{R}^c$. -/
def reactionSpace {c : ℕ} (x : Fin (c + 2) → Fin c → ℝ) :
    Submodule ℝ (Fin (c + 2) → ℝ) where
  carrier := {ν | ∀ j : Fin c, ∑ k : Fin (c + 2), ν k * x k j = 0}
  add_mem' := by
    intro u v hu hv j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hu j, hv j, add_zero]
  zero_mem' := by
    intro j
    simp
  smul_mem' := by
    intro a u hu j
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hu j, mul_zero]

/-- **Molar volume.** The pressure derivative of the molar Gibbs energy $G_k(P, T)$, giving the
molar volume $V_k(P, T) = \partial_P G_k(P, T)$. -/
noncomputable def molarVolume (G : ℝ × ℝ → ℝ) (P T : ℝ) : ℝ :=
  deriv (fun p => G (p, T)) P

/-- **Molar entropy.** The negative temperature derivative of the molar Gibbs energy $G_k(P, T)$,
giving the molar entropy $S_k(P, T) = -\partial_T G_k(P, T)$. -/
noncomputable def molarEntropy (G : ℝ × ℝ → ℝ) (P T : ℝ) : ℝ :=
  -deriv (fun t => G (P, t)) T

/-- **Schreinemakers system.** Thermodynamic nondegeneracy and invariant-point hypotheses for a
$c$-component, $(c + 2)$-phase Schreinemakers bundle at $(P_0, T_0)$, with $c \ge 1$ and $C^2$
molar Gibbs energies $G_k$: all $c + 2$ phases coexist at $(P_0, T_0)$, that is
$G_k(P_0, T_0) = \lambda \cdot x_k$ for one chemical-potential vector $\lambda \in \mathbb{R}^c$;
(N1) any $c$ of the compositions $x_k$ are linearly independent; and (N2) no nonzero reaction
$\nu \in \mathcal{R}$ has $\Delta V = \Delta S = 0$ at $(P_0, T_0)$. -/
structure SchreinemakersSystem (c : ℕ) where
  hc : 1 ≤ c
  comp : Fin (c + 2) → Fin c → ℝ
  gibbs : Fin (c + 2) → ℝ × ℝ → ℝ
  P₀ : ℝ
  T₀ : ℝ
  gibbs_smooth : ∀ k, ContDiff ℝ 2 (gibbs k)
  invariant_point : ∃ lam : Fin c → ℝ,
    ∀ k : Fin (c + 2), gibbs k (P₀, T₀) = ∑ m : Fin c, lam m * comp k m
  nondeg_comp : ∀ s : Finset (Fin (c + 2)), s.card = c →
    LinearIndependent ℝ (fun k : s => comp k.1)
  nondeg_thermo : ∀ ν ∈ reactionSpace comp,
    (∑ k : Fin (c + 2), ν k * molarVolume (gibbs k) P₀ T₀ = 0 ∧
     ∑ k : Fin (c + 2), ν k * molarEntropy (gibbs k) P₀ T₀ = 0) →
    ν = 0

/-- **Stable divariant assemblage.** The $c$-phase divariant assemblage omitting phases $i$ and
$j$ is stable at $(P, T)$: some chemical-potential vector $\mu \in \mathbb{R}^c$ matches the $c$
present phases, $G_k = \mu \cdot x_k$, while both absent phases have strictly higher molar Gibbs
energy, $G_i > \mu \cdot x_i$ and $G_j > \mu \cdot x_j$. -/
def IsDivariantStable {c : ℕ} (sys : SchreinemakersSystem c)
    (i j : Fin (c + 2)) (p : ℝ × ℝ) : Prop :=
  ∃ μ : Fin c → ℝ,
    (∀ k : Fin (c + 2), k ≠ i → k ≠ j →
      sys.gibbs k p = ∑ m : Fin c, μ m * sys.comp k m) ∧
    sys.gibbs i p > ∑ m : Fin c, μ m * sys.comp i m ∧
    sys.gibbs j p > ∑ m : Fin c, μ m * sys.comp j m

/-- **Schreinemakers's metamorphic phase-diagram rule.**
Around a nondegenerate invariant point $(P_0, T_0)$ of a $c$-component, $(c + 2)$-phase system
satisfying (N1) and (N2):
1. The reaction space $\mathcal{R}$ has dimension $2$.
2. For each absent phase $i$, there is a reaction $\nu^{(i)} \in \mathcal{R}$ with $\nu^{(i)}_i = 0$
   and $\nu^{(i)}_k \ne 0$ for all $k \ne i$, unique up to nonzero real scaling.
3. The normal vectors $(\Delta V^{(i)}, -\Delta S^{(i)})$ of the $c + 2$ univariant curves
   $\Delta G^{(i)}(P, T) = 0$ at $(P_0, T_0)$ are pairwise non-collinear (giving pairwise distinct
   Clapeyron lines $dP/dT = \Delta S^{(i)}/\Delta V^{(i)}$ when $\Delta V^{(i)} \ne 0$).
4. Each univariant curve $(i)$ has a $C^2$ local parameterization $\gamma_i$ through $(P_0, T_0)$
   with nonzero tangent ray $u_i = \gamma_i'(0)$ whose positive half ($t > 0$) is stable
   ($G_i > \mu \cdot x_i$) and negative half ($t < 0$) is metastable ($G_i < \mu \cdot x_i$).
5. For every pair $i \ne j$, the stable rays $u_i$ and $u_j$ are linearly independent (spanning an
   angle strictly less than $\pi$, the Morey–Schreinemakers rule), every ray strictly inside the
   positive cone $\{a u_i + b u_j : a > 0,\ b > 0\}$ enters the stable divariant field of the
   assemblage omitting $i$ and $j$, and every ray outside the closed positive cone leaves it for
   small positive step size.

Sources: F. A. H. Schreinemakers, *In-, mono- and divariant equilibria*,
Proceedings of the Koninklijke Akademie van Wetenschappen te Amsterdam
(1915–1925); E-an Zen, *Construction of Pressure-Temperature Diagrams for
Multicomponent Systems After the Method of Schreinemakers: A Geometric
Approach*, U.S. Geological Survey Bulletin 1225 (1966); F. S. Spear,
*Metamorphic Phase Equilibria and Pressure-Temperature-Time Paths*,
Mineralogical Society of America (1993). -/
public theorem_wanted schreinemakers_metamorphic_phase_diagram_rule
    {c : ℕ} (sys : SchreinemakersSystem c) :
    Module.finrank ℝ (reactionSpace sys.comp) = 2 ∧
    (∀ i : Fin (c + 2),
      ∃ ν : Fin (c + 2) → ℝ,
        ν ∈ reactionSpace sys.comp ∧
        ν i = 0 ∧
        (∀ k : Fin (c + 2), k ≠ i → ν k ≠ 0) ∧
        (∀ μ ∈ reactionSpace sys.comp, μ i = 0 → ∃ a : ℝ, μ = a • ν)) ∧
    (∀ (i j : Fin (c + 2)) (νi νj : Fin (c + 2) → ℝ),
      i ≠ j →
      νi ∈ reactionSpace sys.comp → νi i = 0 → νi ≠ 0 →
      νj ∈ reactionSpace sys.comp → νj j = 0 → νj ≠ 0 →
      let dVi := ∑ k, νi k * molarVolume (sys.gibbs k) sys.P₀ sys.T₀
      let dSi := ∑ k, νi k * molarEntropy (sys.gibbs k) sys.P₀ sys.T₀
      let dVj := ∑ k, νj k * molarVolume (sys.gibbs k) sys.P₀ sys.T₀
      let dSj := ∑ k, νj k * molarEntropy (sys.gibbs k) sys.P₀ sys.T₀
      dVi * dSj - dSi * dVj ≠ 0) ∧
    (∃ (ε : ℝ) (_ : 0 < ε) (γ : Fin (c + 2) → ℝ → ℝ × ℝ) (u : Fin (c + 2) → ℝ × ℝ),
      (∀ i : Fin (c + 2),
        ContDiffOn ℝ 2 (γ i) (Ioo (-ε) ε) ∧
        γ i 0 = (sys.P₀, sys.T₀) ∧
        u i = (deriv (fun t => (γ i t).1) 0, deriv (fun t => (γ i t).2) 0) ∧
        u i ≠ 0 ∧
        (∀ t ∈ Ioo 0 ε,
          ∃ μ : Fin c → ℝ,
            (∀ k : Fin (c + 2), k ≠ i →
              sys.gibbs k (γ i t) = ∑ m : Fin c, μ m * sys.comp k m) ∧
            sys.gibbs i (γ i t) > ∑ m : Fin c, μ m * sys.comp i m) ∧
        (∀ t ∈ Ioo (-ε) 0,
          ∃ μ : Fin c → ℝ,
            (∀ k : Fin (c + 2), k ≠ i →
              sys.gibbs k (γ i t) = ∑ m : Fin c, μ m * sys.comp k m) ∧
            sys.gibbs i (γ i t) < ∑ m : Fin c, μ m * sys.comp i m)) ∧
      (∀ i j : Fin (c + 2), i ≠ j →
        (u i).1 * (u j).2 - (u i).2 * (u j).1 ≠ 0 ∧
        (∀ a b : ℝ, 0 < a → 0 < b →
          ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
            IsDivariantStable sys i j
              (sys.P₀ + t * (a * (u i).1 + b * (u j).1),
               sys.T₀ + t * (a * (u i).2 + b * (u j).2))) ∧
        (∀ w : ℝ × ℝ,
          (¬ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
            w = (a * (u i).1 + b * (u j).1, a * (u i).2 + b * (u j).2)) →
          ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
            ¬ IsDivariantStable sys i j (sys.P₀ + t * w.1, sys.T₀ + t * w.2))))

end

end WantedExt.EarthScience.MagmaDynamicsMetamorphicPhaseRulesWanted
