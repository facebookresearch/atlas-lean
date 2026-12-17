/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Fellner–Morgan–Tang global classical solutions for mass-controlled quadratic systems

Let $\Omega \subseteq \mathbb R^d$, $d \ge 1$, be a bounded domain with smooth boundary, let
$D_i > 0$, and let $f : \mathbb R^m \to \mathbb R^m$ be locally Lipschitz, quasi-positive,
mass controlled and of at most quadratic growth. Then
$\partial_t u_i = D_i \Delta u_i + f_i(u)$ with homogeneous Neumann conditions and nonnegative
bounded initial data has a unique global classical solution, which is nonnegative and bounded on
every finite time window. For the mass-action system of the reversible reaction
$A_1 + A_2 \rightleftharpoons A_3 + A_4$ with positive initial masses, solutions are bounded
uniformly in time and the three masses $M_{13}$, $M_{23}$ and $M_{24}$ are conserved.

Source: K. Fellner, J. Morgan and B. Q. Tang, *Global classical solutions to quadratic systems
with mass control in arbitrary dimensions*, arXiv:1808.01315v2 (2019), Theorem 1.1,
Remark 1.1(i), Definition 1.1, §5.1 and Theorem 5.1; published in Annales de l'Institut Henri
Poincaré C, Analyse non linéaire 37 (2020), no. 2, 281–307 (published version not read;
unverified).
-/

@[expose] public section

namespace WantedExt.Chemistry.StoichiometricKinetics

open MeasureTheory Filter
open scoped Topology

/-- **Fellner–Morgan–Tang global existence for mass-controlled quadratic systems.** Let
$d \ge 1$ and let $\Omega \subseteq \mathbb R^d$ be a bounded domain with smooth boundary and
outer unit normal $\nu$: $\Omega$ is open, bounded and connected, and near every boundary point
$x_0$ there are a neighborhood $U$ and an infinitely differentiable $\varphi$ with
$\Omega \cap U = \{\varphi < 0\} \cap U$, and $\nabla\varphi \ne 0$ and
$\nu = \nabla\varphi / \lvert \nabla\varphi \rvert$ on $U \cap \partial\Omega$. Let
$D_1, \dots, D_m > 0$ and let $f : \mathbb R^m \to \mathbb R^m$ be

- locally Lipschitz;
- quasi-positive: $f_i(u) \ge 0$ whenever $u \in [0, \infty)^m$ and $u_i = 0$;
- mass controlled: there are $a \in (0, \infty)^m$, $K_0 \ge 0$ and a real $K_1$ with
  $\sum_i a_i f_i(u) \le K_0 + K_1 \sum_i u_i$ for all $u \in [0, \infty)^m$;
- of at most quadratic growth: there is $K$ with
  $\lVert f(u) \rVert \le K (1 + \lVert u \rVert^2)$ for all $u \in \mathbb R^m$, in the
  maximum norm.

Let $u_0 : \mathbb R^d \to \mathbb R^m$ have components that are almost everywhere strongly
measurable on $\Omega$, with $0 \le u_{0,i}(x) \le C$ for some $C$ and almost every
$x \in \Omega$. Call $u : \mathbb R \times \mathbb R^d \to \mathbb R^m$ a global classical
solution when: for each $t > 0$, $u(t, \cdot)$ is twice continuously differentiable on an open
set containing $\overline\Omega$; $u$ is continuous and differentiable in $t$, with continuous
time derivative, on $(0, \infty) \times \overline\Omega$;
$\partial_t u_i = D_i \Delta u_i + f_i(u)$ on $(0, \infty) \times \Omega$ and
$\nu \cdot \nabla u_i = 0$ on $(0, \infty) \times \partial\Omega$; and
$\int_\Omega \sum_i \lvert u_i(t, x) - u_{0,i}(x) \rvert \, dx \to 0$ as $t \to 0^+$. Then there
is a global classical solution $u$ that is bounded on $(0, T) \times \overline\Omega$ for every
$T > 0$ and nonnegative on $(0, \infty) \times \overline\Omega$, and every global classical
solution $v$ that is bounded on $(0, T) \times \overline\Omega$ for every $T > 0$ agrees with $u$
on $(0, \infty) \times \overline\Omega$.

The source's growth condition allows exponent $2 + \varepsilon$; quadratic growth is the case
used here. Its classical solutions (Definition 1.1) are continuous in time with values in
$L^p(\Omega)$ and infinitely differentiable for positive times; the source does not state the
theorem, or uniqueness, for the class of solutions defined here.

Source: K. Fellner, J. Morgan and B. Q. Tang, *Global classical solutions to quadratic systems
with mass control in arbitrary dimensions*, arXiv:1808.01315v2 (2019), Theorem 1.1, with
Remark 1.1(i) for the weights $a_i$, assumptions (A1)–(A5) and Definition 1.1; published in
Annales de l'Institut Henri Poincaré C, Analyse non linéaire 37 (2020), 281–307 (published
version not read; unverified). -/
public theorem_wanted fmt_global_classical_solution {d m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (D : Fin m → ℝ)
    (f : (Fin m → ℝ) → Fin m → ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) :
    let lap : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ := fun g x ↦
      ∑ k : Fin d, inner ℝ (EuclideanSpace.single k (1 : ℝ))
        (fderiv ℝ (gradient g) x (EuclideanSpace.single k 1))
    let smooth : Prop := IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
      ∀ x₀ ∈ frontier Ω, ∃ U ∈ 𝓝 x₀, ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ (∀ x ∈ U, (x ∈ Ω ↔ φ x < 0)) ∧
        ∀ x ∈ U ∩ frontier Ω, gradient φ x ≠ 0 ∧ ν x = ‖gradient φ x‖⁻¹ • gradient φ x
    let admissible : Prop :=
      LocallyLipschitz f ∧
      (∀ u : Fin m → ℝ, (∀ j, 0 ≤ u j) → ∀ i, u i = 0 → 0 ≤ f u i) ∧
      (∃ (a : Fin m → ℝ) (K₀ K₁ : ℝ), (∀ i, 0 < a i) ∧ 0 ≤ K₀ ∧
        ∀ u : Fin m → ℝ, (∀ j, 0 ≤ u j) → ∑ i, a i * f u i ≤ K₀ + K₁ * ∑ i, u i) ∧
      ∃ K : ℝ, ∀ u : Fin m → ℝ, ‖f u‖ ≤ K * (1 + ‖u‖ ^ 2)
    let initial : Prop :=
      (∀ i, AEStronglyMeasurable (fun x ↦ u₀ x i) (volume.restrict Ω)) ∧
        ∃ C : ℝ, ∀ᵐ x ∂(volume.restrict Ω), ∀ i, 0 ≤ u₀ x i ∧ u₀ x i ≤ C
    let isSolution : (ℝ → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → Prop := fun u ↦
      (∀ t : ℝ, 0 < t → ∃ U, IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 2 (u t) U) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ u p.1 p.2)
        (Set.Ioi 0 ×ˢ closure Ω) ∧
      (∀ t : ℝ, 0 < t → ∀ x ∈ closure Ω, DifferentiableAt ℝ (fun τ ↦ u τ x) t) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun τ ↦ u τ p.2) p.1)
        (Set.Ioi 0 ×ˢ closure Ω) ∧
      (∀ t : ℝ, 0 < t → ∀ x ∈ Ω, ∀ i,
        deriv (fun τ ↦ u τ x i) t = D i * lap (fun z ↦ u t z i) x + f (u t x) i) ∧
      (∀ t : ℝ, 0 < t → ∀ x ∈ frontier Ω, ∀ i,
        inner ℝ (ν x) (gradient (fun z ↦ u t z i) x) = 0) ∧
      Tendsto (fun t ↦ ∫ x in Ω, ∑ i, |u t x i - u₀ x i|) (𝓝[>] 0) (𝓝 0)
    let boundedFinite : (ℝ → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → Prop := fun u ↦
      ∀ T : ℝ, 0 < T → ∃ C : ℝ, ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ closure Ω, ∀ i, |u t x i| ≤ C
    1 ≤ d → smooth → (∀ i, 0 < D i) → admissible → initial →
      ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → Fin m → ℝ,
        isSolution u ∧ boundedFinite u ∧
        (∀ t : ℝ, 0 < t → ∀ x ∈ closure Ω, ∀ i, 0 ≤ u t x i) ∧
        ∀ v : ℝ → EuclideanSpace ℝ (Fin d) → Fin m → ℝ, isSolution v → boundedFinite v →
          ∀ t : ℝ, 0 < t → ∀ x ∈ closure Ω, v t x = u t x

/-- **Fellner–Morgan–Tang for the reversible reaction $A_1 + A_2 \rightleftharpoons A_3 + A_4$.**
Let $d \ge 1$, let $\Omega \subseteq \mathbb R^d$ be a bounded domain with smooth boundary and
outer unit normal $\nu$ (as in the global existence statement), and let $D_1, \dots, D_4 > 0$.
With both rate constants equal to $1$, the mass-action nonlinearity is
$f_1 = f_2 = u_3 u_4 - u_1 u_2$ and $f_3 = f_4 = u_1 u_2 - u_3 u_4$. Let
$u_0 : \mathbb R^d \to \mathbb R^4$ have components that are almost everywhere strongly
measurable on $\Omega$, almost everywhere nonnegative and essentially bounded on $\Omega$, with
positive initial masses

$$M_{13} = \int_\Omega (u_{0,1} + u_{0,3})\, dx, \qquad
  M_{23} = \int_\Omega (u_{0,2} + u_{0,3})\, dx, \qquad
  M_{24} = \int_\Omega (u_{0,2} + u_{0,4})\, dx .$$

Let $u$ be a global classical solution of $\partial_t u_i = D_i \Delta u_i + f_i(u)$ with
$\nu \cdot \nabla u_i = 0$ on $\partial\Omega$ and initial data $u_0$, in the sense of the
global existence statement, that is bounded on $(0, T) \times \overline\Omega$ for every
$T > 0$. Then $u$ is bounded on $(0, \infty) \times \overline\Omega$, and for every $t > 0$

$$\int_\Omega (u_1 + u_3)(t, x)\, dx = M_{13}, \qquad
  \int_\Omega (u_2 + u_3)(t, x)\, dx = M_{23}, \qquad
  \int_\Omega (u_2 + u_4)(t, x)\, dx = M_{24} .$$

The source states the three conservation laws in §5.1 and, in Theorem 5.1, exponential
convergence in $L^\infty(\Omega)$ of its unique classical solution to the constant equilibrium
with these masses, which gives the uniform bound; it does not state the uniform bound in this
form, or for the class of solutions defined here.

Source: K. Fellner, J. Morgan and B. Q. Tang, *Global classical solutions to quadratic systems
with mass control in arbitrary dimensions*, arXiv:1808.01315v2 (2019), §5.1, system (50) and
Theorem 5.1; published in Annales de l'Institut Henri Poincaré C, Analyse non linéaire 37
(2020), 281–307 (published version not read; unverified). -/
public theorem_wanted fmt_four_species_uniform_bounds {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (D : Fin 4 → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → Fin 4 → ℝ) :
    let lap : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ := fun g x ↦
      ∑ k : Fin d, inner ℝ (EuclideanSpace.single k (1 : ℝ))
        (fderiv ℝ (gradient g) x (EuclideanSpace.single k 1))
    let smooth : Prop := IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
      ∀ x₀ ∈ frontier Ω, ∃ U ∈ 𝓝 x₀, ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ (∀ x ∈ U, (x ∈ Ω ↔ φ x < 0)) ∧
        ∀ x ∈ U ∩ frontier Ω, gradient φ x ≠ 0 ∧ ν x = ‖gradient φ x‖⁻¹ • gradient φ x
    let f : (Fin 4 → ℝ) → Fin 4 → ℝ := fun u ↦ (u 2 * u 3 - u 0 * u 1) • ![1, 1, -1, -1]
    let initial : Prop :=
      (∀ i, AEStronglyMeasurable (fun x ↦ u₀ x i) (volume.restrict Ω)) ∧
        ∃ C : ℝ, ∀ᵐ x ∂(volume.restrict Ω), ∀ i, 0 ≤ u₀ x i ∧ u₀ x i ≤ C
    let isSolution : (ℝ → EuclideanSpace ℝ (Fin d) → Fin 4 → ℝ) → Prop := fun u ↦
      (∀ t : ℝ, 0 < t → ∃ U, IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 2 (u t) U) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ u p.1 p.2)
        (Set.Ioi 0 ×ˢ closure Ω) ∧
      (∀ t : ℝ, 0 < t → ∀ x ∈ closure Ω, DifferentiableAt ℝ (fun τ ↦ u τ x) t) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun τ ↦ u τ p.2) p.1)
        (Set.Ioi 0 ×ˢ closure Ω) ∧
      (∀ t : ℝ, 0 < t → ∀ x ∈ Ω, ∀ i,
        deriv (fun τ ↦ u τ x i) t = D i * lap (fun z ↦ u t z i) x + f (u t x) i) ∧
      (∀ t : ℝ, 0 < t → ∀ x ∈ frontier Ω, ∀ i,
        inner ℝ (ν x) (gradient (fun z ↦ u t z i) x) = 0) ∧
      Tendsto (fun t ↦ ∫ x in Ω, ∑ i, |u t x i - u₀ x i|) (𝓝[>] 0) (𝓝 0)
    1 ≤ d → smooth → (∀ i, 0 < D i) → initial →
      0 < (∫ x in Ω, (u₀ x 0 + u₀ x 2)) → 0 < (∫ x in Ω, (u₀ x 1 + u₀ x 2)) →
      0 < (∫ x in Ω, (u₀ x 1 + u₀ x 3)) →
        ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → Fin 4 → ℝ, isSolution u →
          (∀ T : ℝ, 0 < T → ∃ C : ℝ, ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ closure Ω, ∀ i, |u t x i| ≤ C) →
            (∃ C : ℝ, ∀ t : ℝ, 0 < t → ∀ x ∈ closure Ω, ∀ i, |u t x i| ≤ C) ∧
            ∀ t : ℝ, 0 < t →
              (∫ x in Ω, (u t x 0 + u t x 2)) = (∫ x in Ω, (u₀ x 0 + u₀ x 2)) ∧
              (∫ x in Ω, (u t x 1 + u t x 2)) = (∫ x in Ω, (u₀ x 1 + u₀ x 2)) ∧
              (∫ x in Ω, (u t x 1 + u t x 3)) = (∫ x in Ω, (u₀ x 1 + u₀ x 3))

end WantedExt.Chemistry.StoichiometricKinetics
