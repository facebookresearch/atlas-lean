/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.StatisticalMechanics.RuellePairPotentialWanted
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Order.Real

/-! # Ruelle's superstability bounds and the Kirkwood–Salsburg equations for continuum gases -/

@[expose] public section

namespace WantedExt.Chemistry.ThermodynamicsCoagulation

open MeasureTheory Set Filter Topology
open WantedExt.StatisticalMechanics (ruellePairEnergy ruelleCubeOccupancy ruelleDensityPenalty)

/-- **Lower regular pair potentials.** A pair potential
$\Phi : \mathbb{R}^d \to \mathbb{R} \cup \{\pm\infty\}$ is lower regular when there is a function
$\Psi : \mathbb{R} \to \mathbb{R}$, decreasing and nonnegative on $[0, \infty)$, with
$\sum_{r \in \mathbb{Z}^d} \Psi(|r|) < \infty$, such that

$$W(X; Y) = \sum_{i=1}^n \sum_{j=1}^m \Phi(x_i - y_j) \ \ge\
  -\sum_{r, s \in \mathbb{Z}^d} \Psi(|r - s|)\, n_r(X)\, n_s(Y)$$

for all finite configurations $X = (x_1, \dots, x_n)$ and $Y = (y_1, \dots, y_m)$ with
$x_i \ne y_j$ for all $i, j$, where $n_r(X)$ is the number of indices $i$ with $x_i$ in the unit
cube $r + [0, 1)^d$ and $|r|$ is the Euclidean norm of $r$.

Source: D. Ruelle, *Superstable interactions in classical statistical mechanics*, Communications
in Mathematical Physics 18 (1970), no. 2, 127–159, https://doi.org/10.1007/bf01646091
(not read; unverified). -/
def IsLowerRegularPairPotential {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → EReal) : Prop :=
  ∃ Ψ : ℝ → ℝ, AntitoneOn Ψ (Ici 0) ∧ (∀ t, 0 ≤ t → 0 ≤ Ψ t) ∧
    Summable (fun r : Fin d → ℤ => Ψ (Real.sqrt (∑ k, ((r k : ℝ)) ^ 2))) ∧
    ∀ (n m : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)),
      (∀ i j, x i ≠ y j) →
        ((-(∑ᶠ (r : Fin d → ℤ) (s : Fin d → ℤ),
            Ψ (Real.sqrt (∑ k, (((r k - s k : ℤ) : ℝ)) ^ 2)) *
              ruelleCubeOccupancy x r * ruelleCubeOccupancy y s) : ℝ) : EReal) ≤
          ∑ i, ∑ j, Φ (x i - y j)

/-- **The Kirkwood–Salsburg equations.** For $\beta \in \mathbb{R}$, a pair potential
$\Phi : \mathbb{R}^d \to \mathbb{R} \cup \{\pm\infty\}$ and a complex activity $z$, a family
$\rho = (\rho_n)_{n \ge 0}$ of functions $\rho_n : (\mathbb{R}^d)^n \to \mathbb{C}$ solves the
Kirkwood–Salsburg equations when $\rho_0 = 1$, each $\rho_n$ is symmetric under permutations of
its arguments, and for every $k \ge 0$ and almost every $(x_1, \dots, x_{k+1})$

$$\rho_{k+1}(x_1, \dots, x_{k+1}) = z\, e^{-\beta W(x_1; x_2, \dots, x_{k+1})}
  \sum_{m \ge 0} \frac{1}{m!} \int_{(\mathbb{R}^d)^m} \prod_{j=1}^m
  \bigl(e^{-\beta \Phi(x_1 - y_j)} - 1\bigr)\,
  \rho_{k+m}(x_2, \dots, x_{k+1}, y_1, \dots, y_m)\, dy,$$

where $W(x_1; x_2, \dots, x_{k+1}) = \sum_{j=2}^{k+1} \Phi(x_1 - x_j)$. Here $e^{-\beta w}$ for
$w \in \mathbb{R} \cup \{\pm\infty\}$ is the exponential of $-\beta w$ in
$[0, +\infty]$ converted to a real number: it is $0$ when $-\beta w = -\infty$ (for instance
$w = +\infty$ and $\beta > 0$), and the value $+\infty$ is converted to $0$; an infinite sum
of a series that does not converge (unconditionally) and an integral
of a function that is not integrable are taken to be $0$.

Source: D. Ruelle, *Statistical Mechanics: Rigorous Results*, World Scientific, 1999,
https://doi.org/10.1142/4090, Ch. 4, Sec. 4.2 (not read; unverified); as cited in S. Jansen,
*Cluster expansions for Gibbs point processes*, arXiv:1807.10725v2, Sec. 3, Lemma 3.1, crediting
that chapter. -/
def SolvesKirkwoodSalsburg {d : ℕ} (β : ℝ) (Φ : EuclideanSpace ℝ (Fin d) → EReal) (z : ℂ)
    (ρ : (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ) : Prop :=
  let boltz : EReal → ℝ := fun w => (EReal.exp (-((β : EReal) * w))).toReal
  ρ 0 = (fun _ => 1) ∧
  (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : Fin n → EuclideanSpace ℝ (Fin d)),
    ρ n (x ∘ σ) = ρ n x) ∧
  ∀ k : ℕ, ∀ᵐ x ∂(volume : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin d))),
    ρ (k + 1) x = z * (boltz (∑ j, Φ (x 0 - Fin.tail x j)) : ℂ) *
      ∑' m : ℕ, ((m.factorial : ℂ)⁻¹ * ∫ y : Fin m → EuclideanSpace ℝ (Fin d),
        (∏ j, ((boltz (Φ (x 0 - y j)) - 1 : ℝ) : ℂ)) * ρ (k + m) (Fin.append (Fin.tail x) y))

/-- **The weighted space of correlation sequences.** For $\xi \in \mathbb{R}$, a family
$\rho = (\rho_n)_{n \ge 0}$ of functions $\rho_n : (\mathbb{R}^d)^n \to \mathbb{C}$ lies in $E_\xi$
when there is $M$ with $|\rho_n(x)| \le M \xi^n$ for every $n$ and almost every $x$; that is,
$\sup_n \xi^{-n} \operatorname{ess\,sup} |\rho_n| < \infty$ for $\xi > 0$.

Source: D. Ruelle, *Statistical Mechanics: Rigorous Results*, World Scientific, 1999,
https://doi.org/10.1142/4090, Ch. 4, Sec. 4.2 (not read; unverified). -/
def InCorrelationSpace {d : ℕ} (ξ : ℝ)
    (ρ : (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ) : Prop :=
  ∃ M : ℝ, ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure (Fin n → EuclideanSpace ℝ (Fin d))),
    ‖ρ n x‖ ≤ M * ξ ^ n

/-- **The Kirkwood–Salsburg equations at small activity.** Let $d \in \mathbb{N}$, $\beta > 0$,
and let $\Phi : \mathbb{R}^d \to \mathbb{R} \cup \{+\infty\}$ be an even measurable pair potential
(it never takes the value $-\infty$) that is stable with constant $B \ge 0$, that is,
$U(X) = \sum_{i<j} \Phi(x_i - x_j) \ge -B N$ for every configuration $X$ of $N$ points, and
regular, that is, $x \mapsto e^{-\beta \Phi(x)} - 1$ is integrable on $\mathbb{R}^d$. Let
$C(\beta) = \int |e^{-\beta \Phi(x)} - 1|\, dx > 0$, $\xi = C(\beta)^{-1}$ and
$z_0 = (e^{2\beta B + 1} C(\beta))^{-1}$. For a real activity $z$ and $L > 0$ let $\rho_{L,n}$ be
the grand-canonical $n$-point correlation function of the cube $\Lambda_L = [-L, L]^d$: for
$x \in \Lambda_L^n$,

$$\rho_{L,n}(x) = \Xi_L^{-1} \sum_{m \ge 0} \frac{z^{n+m}}{m!} \int_{\Lambda_L^m}
  e^{-\beta U(x, y)}\, dy,\qquad
  \Xi_L = \sum_{m \ge 0} \frac{z^m}{m!} \int_{\Lambda_L^m} e^{-\beta U(y)}\, dy,$$

and $\rho_{L,n}(x) = 0$ outside $\Lambda_L^n$. Then there is a family $\rho^{(z)}$,
$z \in \mathbb{C}$, such that:

1. for $|z| < z_0$, $\rho^{(z)}$ solves the Kirkwood–Salsburg equations at activity $z$ and lies
   in $E_\xi$;
2. for $|z| < z_0$, every solution of the Kirkwood–Salsburg equations at activity $z$ in $E_\xi$
   agrees with $\rho^{(z)}$ almost everywhere, for each $n$;
3. for every $n$ and $x$, the map $z \mapsto \rho_n^{(z)}(x)$ is analytic on the disc $|z| < z_0$;
4. for real $0 < z < z_0$, $\rho_{L,n}(x) \to \rho_n^{(z)}(x)$ as $L \to \infty$, for every $n$ and
   $x$.

The weights $e^{-\beta w}$, infinite sums and integrals follow the conventions of the
Kirkwood–Salsburg equations above.

Source: D. Ruelle, *Statistical Mechanics: Rigorous Results*, World Scientific, 1999,
https://doi.org/10.1142/4090, Ch. 4, Sec. 4.2 (not read; unverified); as cited, for nonnegative
potentials and the fixed-point argument, in S. Jansen, *Cluster expansions for Gibbs point
processes*, arXiv:1807.10725v2, Sec. 3, Lemmas 3.1 and 3.2, crediting that chapter. -/
public theorem_wanted ruelle_kirkwoodSalsburg_small_activity {d : ℕ} (β : ℝ) (hβ : 0 < β)
    (Φ : EuclideanSpace ℝ (Fin d) → EReal) (hΦm : Measurable Φ) (hΦe : ∀ x, Φ (-x) = Φ x)
    (hΦb : ∀ x, Φ x ≠ ⊥) (B : ℝ) (hB : 0 ≤ B)
    (hstab : ∀ (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d)),
      ((-(B * N) : ℝ) : EReal) ≤ ruellePairEnergy Φ x) :
    let boltz : EReal → ℝ := fun w => (EReal.exp (-((β : EReal) * w))).toReal
    let box : ℝ → Set (EuclideanSpace ℝ (Fin d)) := fun L => {x | ∀ k, -L ≤ x k ∧ x k ≤ L}
    let corr : ℝ → ℝ → (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun z L n =>
      (Set.pi Set.univ fun _ : Fin n => box L).indicator fun x =>
        (∑' m : ℕ, z ^ (n + m) / m.factorial *
          ∫ y in Set.pi Set.univ (fun _ : Fin m => box L),
            boltz (ruellePairEnergy Φ (Fin.append x y))) /
        ∑' m : ℕ, z ^ m / m.factorial *
          ∫ y in Set.pi Set.univ (fun _ : Fin m => box L), boltz (ruellePairEnergy Φ y)
    let Cβ := ∫ x, |boltz (Φ x) - 1|
    let ξ := Cβ⁻¹
    let z₀ := (Real.exp (2 * β * B + 1) * Cβ)⁻¹
    Integrable (fun x => boltz (Φ x) - 1) → 0 < Cβ →
    ∃ ρ : ℂ → (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ,
      (∀ z : ℂ, ‖z‖ < z₀ → SolvesKirkwoodSalsburg β Φ z (ρ z) ∧ InCorrelationSpace ξ (ρ z)) ∧
      (∀ z : ℂ, ‖z‖ < z₀ → ∀ ρ' : (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ,
        SolvesKirkwoodSalsburg β Φ z ρ' → InCorrelationSpace ξ ρ' →
          ∀ n : ℕ, ρ' n =ᵐ[volume] ρ z n) ∧
      (∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)),
        AnalyticOnNhd ℂ (fun z => ρ z n x) (Metric.ball 0 z₀)) ∧
      ∀ z : ℝ, 0 < z → z < z₀ → ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)),
        Tendsto (fun L : ℝ => (corr z L n x : ℂ)) atTop (𝓝 (ρ (z : ℂ) n x))

/-- **Ruelle's superstability bound on correlation functions.** Let $d \in \mathbb{N}$,
$\beta > 0$ and $z > 0$, and let $\Phi : \mathbb{R}^d \to \mathbb{R} \cup \{+\infty\}$ be an even
measurable pair potential (it never takes the value $-\infty$) that is lower regular and
superstable: there are $A > 0$ and $B \ge 0$ with

$$U(X) = \sum_{i<j} \Phi(x_i - x_j) \ \ge\
  \sum_{r \in \mathbb{Z}^d} \bigl(A\, n_r(X)^2 - B\, n_r(X)\bigr)$$

for every finite configuration $X$, where $n_r(X)$ is the number of points of $X$ in the unit cube
$r + [0, 1)^d$. Then there is $\xi > 0$ such that the grand-canonical correlation functions of all
cubes $\Lambda_L = [-L, L]^d$, $L > 0$, at activity $z$ satisfy

$$\rho_{L,n}(x_1, \dots, x_n) \le \xi^n \qquad\text{for all } n \text{ and } x_1, \dots, x_n,$$

where, for $x \in \Lambda_L^n$,
$\rho_{L,n}(x) = \Xi_L^{-1} \sum_{m \ge 0} \frac{z^{n+m}}{m!}
\int_{\Lambda_L^m} e^{-\beta U(x, y)}\, dy$ with
$\Xi_L = \sum_{m \ge 0} \frac{z^m}{m!} \int_{\Lambda_L^m} e^{-\beta U(y)}\, dy$, and
$\rho_{L,n}(x) = 0$ outside $\Lambda_L^n$. Here $e^{-\beta w}$ for
$w \in \mathbb{R} \cup \{+\infty\}$ is $0$ for $w = +\infty$; an infinite sum of a series that does
not converge (unconditionally) and an integral of a function that is not integrable are taken to
be $0$.

Source: D. Ruelle, *Superstable interactions in classical statistical mechanics*, Communications
in Mathematical Physics 18 (1970), no. 2, 127–159, https://doi.org/10.1007/bf01646091
(not read; unverified). -/
public theorem_wanted ruelle_superstability_bound {d : ℕ} (β : ℝ) (hβ : 0 < β)
    (Φ : EuclideanSpace ℝ (Fin d) → EReal) (hΦm : Measurable Φ) (hΦe : ∀ x, Φ (-x) = Φ x)
    (hΦb : ∀ x, Φ x ≠ ⊥) (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B)
    (hsup : ∀ (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d)),
      (ruelleDensityPenalty A B x : EReal) ≤ ruellePairEnergy Φ x)
    (hlr : IsLowerRegularPairPotential Φ) (z : ℝ) (hz : 0 < z) :
    let boltz : EReal → ℝ := fun w => (EReal.exp (-((β : EReal) * w))).toReal
    let box : ℝ → Set (EuclideanSpace ℝ (Fin d)) := fun L => {x | ∀ k, -L ≤ x k ∧ x k ≤ L}
    let corr : ℝ → (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun L n =>
      (Set.pi Set.univ fun _ : Fin n => box L).indicator fun x =>
        (∑' m : ℕ, z ^ (n + m) / m.factorial *
          ∫ y in Set.pi Set.univ (fun _ : Fin m => box L),
            boltz (ruellePairEnergy Φ (Fin.append x y))) /
        ∑' m : ℕ, z ^ m / m.factorial *
          ∫ y in Set.pi Set.univ (fun _ : Fin m => box L), boltz (ruellePairEnergy Φ y)
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ L : ℝ, 0 < L → ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)),
      corr L n x ≤ ξ ^ n

end WantedExt.Chemistry.ThermodynamicsCoagulation
