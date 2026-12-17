/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.ConditionalProbability

/-!
# Immune repertoires and hematopoiesis

Six statements to prove from mathematical immunology and hematology, in three groups. The exact
hypotheses and conclusions are in the docstrings of the statements.

1. **Perelson–Oster shape-space covering.** Receptor and antigen shapes are points of the
   Euclidean space $\mathbb{R}^d$, and a clone recognizes every antigen shape at distance less
   than $\varepsilon$ from its own shape. For $N$ clones with independent shapes uniformly
   distributed on a region $S$ of finite volume, an antigen whose $\varepsilon$-ball lies in $S$
   escapes the whole repertoire with probability exactly $(1 - p)^N$, which is at most
   $e^{-N p}$, where $p$ is the fraction of the volume of $S$ covered by one $\varepsilon$-ball;
   two inequalities between $N p$ and $\log(1 / \delta)$ bound the number of clones needed for
   escape probability at most $\delta$. With $M$ self antigens of independent uniform shapes, a
   single clone recognizes a given antigen whose $2 \varepsilon$-ball lies in $S$ and survives
   negative selection with probability $q (1 - q)^M$, where $q$ is that same volume fraction;
   over the radii with $q \le 1$, this is maximal at the radius with $q = 1 / (M + 1)$ and only
   there.
2. **Nowak–May antigenic diversity threshold.** In the $n$-strain model of antigenic variation,
   with strain replication rates $r_i$, killing rates $p$ and $s$ and stimulation rates $k$ and
   $k'$ of the specific and cross-reactive immune responses, and impairment rate $u$, the total
   viral load tends to infinity when $\sum_i (u r_i - s k') > p k$ and, initially, the specific
   responses sum to at most $k / u$ and the cross-reactive response is at most $k' / u$; it tends
   to $0$ when $n (u r_i - s k') < p k$ for every strain $i$.
3. **Mackey–Glass hematopoiesis.** The delay equation
   $$P'(t) = \frac{\beta \theta^n P(t - \tau)}{\theta^n + P(t - \tau)^n} - \gamma P(t),$$
   with $\beta > \gamma > 0$, $\theta > 0$ and $n > 0$, has exactly one positive steady state
   $P^* = \theta (\beta / \gamma - 1)^{1 / n}$. With the feedback gain
   $B = \gamma (n (1 - \gamma / \beta) - 1)$, the roots of the characteristic function
   $z + \gamma + B e^{-z \tau}$ have negative real part for every delay $\tau \ge 0$ when
   $B \le \gamma$; when $B > \gamma$ they do so exactly up to the critical delay
   $\tau_c = \arccos(-\gamma / B) / \sqrt{B^2 - \gamma^2}$, where a root crosses the imaginary
   axis from left to right, and nonconstant periodic solutions bifurcate from $P^*$ at $\tau_c$.
   Neither the direction of the bifurcation nor any route to chaos is stated here.

## References

- A. S. Perelson and G. F. Oster, *Theoretical studies of clonal selection: minimal antibody
  repertoire size and reliability of self–non-self discrimination*, J. Theor. Biol. 81 (1979),
  645–670 (not read; unverified). Credited for the escape-probability statement and for the
  single-clone probability in the self-tolerance statement.
- R. J. De Boer and A. S. Perelson, *How diverse should the immune system be?*, Proc. R. Soc.
  Lond. B 252 (1993), 171–175 (not read; unverified). Credited for the optimal cross-reactivity
  radius in the self-tolerance statement.
- M. A. Nowak and R. M. May, *Mathematical biology of HIV infections: antigenic variation and
  diversity threshold*, Math. Biosci. 106 (1991), 1–21 (not read; unverified). Credited for the
  antigenic variation model and the diversity threshold statement.
- M. A. Nowak, R. M. Anderson, A. R. McLean, T. F. W. Wolfs, J. Goudsmit and R. M. May,
  *Antigenic diversity thresholds and the development of AIDS*, Science 254 (1991), 963–969
  (not read; unverified). Credited for the diversity threshold statement.
- M. C. Mackey and L. Glass, *Oscillation and chaos in physiological control systems*, Science
  197 (1977), 287–289 (not read; unverified). Credited for the hematopoiesis equation and the
  three statements about it.
- N. D. Hayes, *Roots of the transcendental equation associated with a certain
  difference-differential equation*, J. London Math. Soc. 25 (1950), 226–232
  (not read; unverified). Credited for the characteristic-root statement.
- J. K. Hale and S. M. Verduyn Lunel, *Introduction to Functional Differential Equations*,
  Springer, 1993, Section 11.1 (not read; unverified). Credited for the Hopf bifurcation theorem
  for retarded functional differential equations behind the periodic-orbit statement.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace WantedExt.Biology.ImmuneRepertoiresHematopoiesisWanted

/-! ## Perelson–Oster shape-space covering -/

/-- **Perelson–Oster escape probability and completeness threshold, as a statement to prove.**

Let $d$ and $N$ be natural numbers, let $\lambda$ be Lebesgue measure on the Euclidean space
$\mathbb{R}^d$, and for $a \in \mathbb{R}^d$ and real $r$ let
$B(a, r) = \{ b \in \mathbb{R}^d : |b - a| < r \}$ be the open ball of center $a$ and radius $r$.
Let $S \subseteq \mathbb{R}^d$ satisfy $\lambda(S) < \infty$, let $\varepsilon > 0$, and let
$y \in \mathbb{R}^d$ satisfy $B(y, \varepsilon) \subseteq S$. Put
$$p = \frac{\lambda(B(0, \varepsilon))}{\lambda(S)},$$
let $\mu_S(A) = \lambda(A \cap S) / \lambda(S)$ be the uniform probability measure on $S$, and let
$P$ be the probability, for independent random points $x_1, \dots, x_N$ of $\mathbb{R}^d$ each
with law $\mu_S$, that $|y - x_i| \ge \varepsilon$ for every $i$. Then:

1. $0 < p \le 1$;
2. $P = (1 - p)^N$;
3. $P \le e^{-N p}$;
4. for every real $\delta$ with $0 < \delta \le 1$: if $\log(1 / \delta) \le N p$, then
   $P \le \delta$; and if $P \le \delta$, then $(1 - p) \log(1 / \delta) \le N p$.

In the model, $x_i$ is the receptor shape of clone $i$ of a repertoire of $N$ clones, a clone
recognizes the antigen shapes in the open ball of radius $\varepsilon$ around its own shape, and
$P$ is the probability that an antigen of shape $y$ escapes recognition by every clone.

Source: credited to A. S. Perelson and G. F. Oster, *Theoretical studies of clonal selection:
minimal antibody repertoire size and reliability of self–non-self discrimination*, J. Theor.
Biol. 81 (1979), 645–670 (not read; unverified). Which of clauses 1 to 4 that paper states, and
under which hypotheses, has not been checked; the exact form above is this file's formulation. -/
theorem_wanted perelson_oster_escape_probability
    (d N : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) (hS : volume S ≠ ⊤)
    (y : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (hε : 0 < ε) (hyS : Metric.ball y ε ⊆ S) :
    let p := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) / volume.real S
    let P := (Measure.pi fun _ : Fin N => ProbabilityTheory.cond volume S).real
      {x | ∀ i, y ∉ Metric.ball (x i) ε}
    0 < p ∧ p ≤ 1 ∧
    P = (1 - p) ^ N ∧
    P ≤ Real.exp (-((N : ℝ) * p)) ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (Real.log δ⁻¹ ≤ (N : ℝ) * p → P ≤ δ) ∧
      (P ≤ δ → (1 - p) * Real.log δ⁻¹ ≤ (N : ℝ) * p)

/-- **Self-tolerance and the optimal cross-reactivity radius, as a statement to prove.**

Let $d \ge 1$ and $M$ be natural numbers, let $\lambda$ be Lebesgue measure on the Euclidean space
$\mathbb{R}^d$, and for $a \in \mathbb{R}^d$ and real $r$ let
$B(a, r) = \{ b \in \mathbb{R}^d : |b - a| < r \}$ be the open ball of center $a$ and radius $r$.
Let $S \subseteq \mathbb{R}^d$ satisfy $0 < \lambda(S) < \infty$, and let
$\mu_S(A) = \lambda(A \cap S) / \lambda(S)$ be the uniform probability measure on $S$. For real
$\varepsilon$ put
$$v(\varepsilon) = \lambda(B(0, \varepsilon)), \qquad
  f(\varepsilon) = \frac{v(\varepsilon)}{\lambda(S)}
    \Bigl(1 - \frac{v(\varepsilon)}{\lambda(S)}\Bigr)^M,$$
and for $y \in \mathbb{R}^d$ let $R(y, \varepsilon)$ be the probability, for independent random
points $x, s_1, \dots, s_M$ of $\mathbb{R}^d$ each with law $\mu_S$, that $|x - y| < \varepsilon$
and $|x - s_j| \ge \varepsilon$ for every $j$. Then:

1. for every $y \in \mathbb{R}^d$ and every $\varepsilon > 0$ with
   $B(y, 2 \varepsilon) \subseteq S$, $R(y, \varepsilon) = f(\varepsilon)$;
2. there is $\varepsilon^* > 0$ with $v(\varepsilon^*) = \lambda(S) / (M + 1)$ such that every
   $\varepsilon > 0$ with $v(\varepsilon) \le \lambda(S)$ has $f(\varepsilon) \le f(\varepsilon^*)$,
   with equality only if $\varepsilon = \varepsilon^*$;
3. $f(\varepsilon^*) = M^M / (M + 1)^{M + 1}$, where $0^0 = 1$.

In the model, $x$ is the receptor shape of one clone, $y$ the shape of an antigen and
$s_1, \dots, s_M$ the shapes of self antigens; $R(y, \varepsilon)$ is the probability that the
clone recognizes the antigen and survives negative selection, that is, recognizes no self
antigen.

Source: credited to A. S. Perelson and G. F. Oster, *Theoretical studies of clonal selection:
minimal antibody repertoire size and reliability of self–non-self discrimination*, J. Theor.
Biol. 81 (1979), 645–670 (not read; unverified), for clause 1, and to R. J. De Boer and
A. S. Perelson, *How diverse should the immune system be?*, Proc. R. Soc. Lond. B 252 (1993),
171–175 (not read; unverified), for clauses 2 and 3. Neither attribution has been checked
against the papers; the exact form above is this file's formulation. -/
theorem_wanted self_tolerance_optimal_cross_reactivity
    (d M : ℕ) (hd : 0 < d) (S : Set (EuclideanSpace ℝ (Fin d))) (hS₀ : volume S ≠ 0)
    (hS : volume S ≠ ⊤) :
    let v : ℝ → ℝ := fun ε => volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε)
    let R : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun y ε =>
      ((ProbabilityTheory.cond volume S).prod
          (Measure.pi fun _ : Fin M => ProbabilityTheory.cond volume S)).real
        {q | dist q.1 y < ε ∧ ∀ j, ε ≤ dist q.1 (q.2 j)}
    let f : ℝ → ℝ := fun ε => v ε / volume.real S * (1 - v ε / volume.real S) ^ M
    (∀ (y : EuclideanSpace ℝ (Fin d)) (ε : ℝ), 0 < ε → Metric.ball y (2 * ε) ⊆ S →
      R y ε = f ε) ∧
    ∃ εStar : ℝ, 0 < εStar ∧ v εStar = volume.real S / ((M : ℝ) + 1) ∧
      (∀ ε : ℝ, 0 < ε → v ε ≤ volume.real S →
        f ε ≤ f εStar ∧ (f ε = f εStar → ε = εStar)) ∧
      f εStar = (M : ℝ) ^ M / ((M : ℝ) + 1) ^ (M + 1)

/-! ## Nowak–May antigenic diversity threshold -/

/-- **Solutions of the Nowak–May model of antigenic variation.**

Let $n$ be a natural number and let $r_1, \dots, r_n$, $p$, $s$, $k$, $k'$ and $u$ be real
numbers. Functions $v_1, \dots, v_n$, $x_1, \dots, x_n$ and $z$ from $\mathbb{R}$ to $\mathbb{R}$
solve the $n$-strain Nowak–May model for $t \ge 0$ when each of them is continuous on
$[0, \infty)$ and, at every $t > 0$, each of them is differentiable with
$$v_i'(t) = v_i(t) \bigl(r_i - p x_i(t) - s z(t)\bigr), \qquad
  x_i'(t) = k v_i(t) - u v(t) x_i(t), \qquad z'(t) = k' v(t) - u v(t) z(t)$$
for every $i$, where $v(t) = \sum_{j=1}^n v_j(t)$. Here $v_i$ is the density of virus strain
$i$, $x_i$ the immune response specific to that strain, $z$ the cross-reactive response, $r_i$
the replication rate of strain $i$, $p$ and $s$ the killing rates of the specific and
cross-reactive responses, $k$ and $k'$ their stimulation rates, and $u$ the rate at which the
total viral load $v$ impairs the immune responses.

Source: derived here. The three differential equations are credited to M. A. Nowak and
R. M. May, *Mathematical biology of HIV infections: antigenic variation and diversity
threshold*, Math. Biosci. 106 (1991), 1–21 (not read; unverified); the solution concept
(continuity on $[0, \infty)$, the equations only at $t > 0$) is this file's choice. -/
def IsAntigenicVariationSolution (n : ℕ) (r : Fin n → ℝ) (p s k k' u : ℝ)
    (v x : Fin n → ℝ → ℝ) (z : ℝ → ℝ) : Prop :=
  (∀ i, ContinuousOn (v i) (Set.Ici 0)) ∧ (∀ i, ContinuousOn (x i) (Set.Ici 0)) ∧
    ContinuousOn z (Set.Ici 0) ∧
    ∀ t : ℝ, 0 < t →
      (∀ i, HasDerivAt (v i) (v i t * (r i - p * x i t - s * z t)) t) ∧
      (∀ i, HasDerivAt (x i) (k * v i t - u * (∑ j, v j t) * x i t) t) ∧
      HasDerivAt z (k' * (∑ j, v j t) - u * (∑ j, v j t) * z t) t

/-- **Nowak–May antigenic diversity threshold, as a statement to prove.**

Let $n$ be a natural number, let $r_1, \dots, r_n$ and $k'$ be real numbers, and let $p > 0$,
$s \ge 0$, $k > 0$ and $u > 0$. Let $v_1, \dots, v_n$, $x_1, \dots, x_n$ and $z$ be real
functions on $\mathbb{R}$, each continuous on $[0, \infty)$ and differentiable at every $t > 0$
with
$$v_i'(t) = v_i(t) \bigl(r_i - p x_i(t) - s z(t)\bigr), \qquad
  x_i'(t) = k v_i(t) - u v(t) x_i(t), \qquad z'(t) = k' v(t) - u v(t) z(t)$$
for every $i$ and every $t > 0$, where $v(t) = \sum_{j=1}^n v_j(t)$ is the total viral load.
Assume $v_i(0) > 0$ for every $i$. Then:

1. (Escape above the threshold.) If $p k < \sum_{i=1}^n (u r_i - s k')$,
   $\sum_{i=1}^n x_i(0) \le k / u$ and $z(0) \le k' / u$, then $v(t) \to \infty$ as
   $t \to \infty$.
2. (Control below the threshold.) If $n (u r_i - s k') < p k$ for every $i$, then $v(t) \to 0$
   as $t \to \infty$; this clause has no hypothesis on $x_i(0)$ or $z(0)$.

In the model, $v_i$ is the density of virus strain $i$, $r_i$ its replication rate, $x_i$ the
immune response specific to strain $i$ and $z$ the cross-reactive response; $p$ and $s$ are the
killing rates of the specific and cross-reactive responses, $k$ and $k'$ their stimulation
rates, and $u$ the rate at which the total viral load impairs the immune responses.

Source: credited to M. A. Nowak and R. M. May, *Mathematical biology of HIV infections:
antigenic variation and diversity threshold*, Math. Biosci. 106 (1991), 1–21
(not read; unverified), and to M. A. Nowak, R. M. Anderson, A. R. McLean, T. F. W. Wolfs,
J. Goudsmit and R. M. May, *Antigenic diversity thresholds and the development of AIDS*,
Science 254 (1991), 963–969 (not read; unverified). Which of clauses 1 and 2 these papers
state, and under which hypotheses, has not been checked; the solution concept, the hypotheses
on the initial immune responses in clause 1 and the exact form above are this file's
formulation. -/
theorem_wanted antigenic_diversity_threshold
    (n : ℕ) (r : Fin n → ℝ) (p s k k' u : ℝ) (hp : 0 < p) (hs : 0 ≤ s) (hk : 0 < k)
    (hu : 0 < u) (v x : Fin n → ℝ → ℝ) (z : ℝ → ℝ)
    (hsol : IsAntigenicVariationSolution n r p s k k' u v x z) (hv₀ : ∀ i, 0 < v i 0) :
    (p * k < ∑ i, (u * r i - s * k') → ∑ i, x i 0 ≤ k / u → z 0 ≤ k' / u →
      Tendsto (fun t => ∑ i, v i t) atTop atTop) ∧
    ((∀ i, (n : ℝ) * (u * r i - s * k') < p * k) →
      Tendsto (fun t => ∑ i, v i t) atTop (𝓝 0))

/-! ## Mackey–Glass hematopoiesis and its delay-induced Hopf bifurcation -/

/-- **Mackey–Glass steady state and linearization, as a statement to prove.**

Let $\beta, \gamma, \theta, n$ be real numbers with $0 < \gamma < \beta$, $\theta > 0$ and
$n > 0$. For $P > 0$ let
$$g(P) = \frac{\beta \theta^n P}{\theta^n + P^n},$$
with real powers, and put
$$P^* = \theta \Bigl(\frac{\beta}{\gamma} - 1\Bigr)^{1 / n}, \qquad
  B = \gamma \Bigl(n \Bigl(1 - \frac{\gamma}{\beta}\Bigr) - 1\Bigr).$$
Then:

1. $P^* > 0$;
2. for every $P > 0$, $g(P) = \gamma P$ if and only if $P = P^*$;
3. $g$ is differentiable at $P^*$ with derivative $g'(P^*) = -B$;
4. $-\gamma < B$.

Here $g$ is the production rate of circulating blood cells in the Mackey–Glass equation
$P'(t) = g(P(t - \tau)) - \gamma P(t)$, with maximal rate $\beta$, threshold $\theta$, Hill
exponent $n$, loss rate $\gamma$ and maturation delay $\tau$; the positive solutions of
$g(P) = \gamma P$ in clause 2 are the positive steady states of that equation, and $B$ is called
its feedback gain at $P^*$.

Source: credited to M. C. Mackey and L. Glass, *Oscillation and chaos in physiological control
systems*, Science 197 (1977), 287–289 (not read; unverified), for the equation. Which of
clauses 1 to 4 that paper states has not been checked; the exact form above is this file's
formulation. -/
theorem_wanted mackey_glass_equilibrium_and_linearization
    (β γ θ n : ℝ) (hγ : 0 < γ) (hβγ : γ < β) (hθ : 0 < θ) (hn : 0 < n) :
    let prodRate : ℝ → ℝ := fun P => β * θ ^ n * P / (θ ^ n + P ^ n)
    let Pstar := θ * (β / γ - 1) ^ (1 / n)
    let B := γ * (n * (1 - γ / β) - 1)
    0 < Pstar ∧
    (∀ P : ℝ, 0 < P → (prodRate P = γ * P ↔ P = Pstar)) ∧
    HasDerivAt prodRate (-B) Pstar ∧
    -γ < B

/-- **Characteristic roots of the linearized Mackey–Glass equation, as a statement to prove.**

Let $\beta, \gamma, n$ be real numbers with $0 < \gamma < \beta$ and $n > 0$, and put
$B = \gamma (n (1 - \gamma / \beta) - 1)$. For a real delay $\tau$ and a complex number $z$ let
$$\Delta_\tau(z) = z + \gamma + B e^{-z \tau},$$
the characteristic function of the linear delay equation $y'(t) = -\gamma y(t) - B y(t - \tau)$;
a root of $\Delta_\tau$ is a complex $z$ with $\Delta_\tau(z) = 0$. Then:

1. (Stability for every delay.) If $B \le \gamma$, then for every $\tau \ge 0$ every root of
   $\Delta_\tau$ has negative real part.
2. If $\gamma < B$, put $\omega_0 = \sqrt{B^2 - \gamma^2}$ and
   $\tau_c = \arccos(-\gamma / B) / \omega_0$, with $\arccos$ taking values in $[0, \pi]$, and
   $$\kappa = -\frac{i \omega_0 (i \omega_0 + \gamma)}{1 + \tau_c (i \omega_0 + \gamma)}.$$
   Then the following hold.
   - $\tau_c > 0$, and for every $\tau$ with $0 \le \tau < \tau_c$ every root of $\Delta_\tau$
     has negative real part.
   - Every root of $\Delta_{\tau_c}$ has nonpositive real part, every root of $\Delta_{\tau_c}$
     with real part $0$ is $i \omega_0$ or $-i \omega_0$, and $i \omega_0$ is a root of
     $\Delta_{\tau_c}$.
   - For every $\tau > \tau_c$, some root of $\Delta_\tau$ has positive real part.
   - (Transversality.) There are $\delta > 0$ and a function $\rho$ from $\mathbb{R}$ to
     $\mathbb{C}$ with $\rho(\tau_c) = i \omega_0$ such that $\rho(\tau)$ is a root of
     $\Delta_\tau$ whenever $|\tau - \tau_c| < \delta$, and $\rho$ is differentiable at $\tau_c$
     with derivative $\rho'(\tau_c) = \kappa$.
   - The real part of $\kappa$ is positive.

Source: credited to N. D. Hayes, *Roots of the transcendental equation associated with a
certain difference-differential equation*, J. London Math. Soc. 25 (1950), 226–232
(not read; unverified), for the location of the roots of this kind of transcendental
equation, and to M. C. Mackey and L. Glass, *Oscillation and chaos in physiological control
systems*, Science 197 (1977), 287–289 (not read; unverified), for the model whose coefficients
enter here. Which clauses either work states has not been checked; the explicit critical
delay, the root derivative and the exact form above are this file's formulation. -/
theorem_wanted mackey_glass_characteristic_roots
    (β γ n : ℝ) (hγ : 0 < γ) (hβγ : γ < β) (hn : 0 < n) :
    let B := γ * (n * (1 - γ / β) - 1)
    let charFn : ℝ → ℂ → ℂ := fun τ z =>
      z + (γ : ℂ) + (B : ℂ) * Complex.exp (-(z * (τ : ℂ)))
    (B ≤ γ → ∀ τ : ℝ, 0 ≤ τ → ∀ z : ℂ, charFn τ z = 0 → z.re < 0) ∧
    (γ < B →
      let ω₀ := Real.sqrt (B ^ 2 - γ ^ 2)
      let τc := Real.arccos (-γ / B) / ω₀
      let rootSpeed : ℂ := -((ω₀ : ℂ) * Complex.I) * ((ω₀ : ℂ) * Complex.I + (γ : ℂ)) /
        (1 + (τc : ℂ) * ((ω₀ : ℂ) * Complex.I + (γ : ℂ)))
      0 < τc ∧
      (∀ τ : ℝ, 0 ≤ τ → τ < τc → ∀ z : ℂ, charFn τ z = 0 → z.re < 0) ∧
      (∀ z : ℂ, charFn τc z = 0 →
        z.re ≤ 0 ∧ (z.re = 0 → z = (ω₀ : ℂ) * Complex.I ∨ z = -((ω₀ : ℂ) * Complex.I))) ∧
      charFn τc ((ω₀ : ℂ) * Complex.I) = 0 ∧
      (∀ τ : ℝ, τc < τ → ∃ z : ℂ, charFn τ z = 0 ∧ 0 < z.re) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∃ ρ : ℝ → ℂ, ρ τc = (ω₀ : ℂ) * Complex.I ∧
        (∀ τ : ℝ, |τ - τc| < δ → charFn τ (ρ τ) = 0) ∧
        HasDerivAt ρ rootSpeed τc) ∧
      0 < rootSpeed.re)

/-- **Delay-induced Hopf bifurcation in the Mackey–Glass equation, as a statement to prove.**

Let $\beta, \gamma, \theta, n$ be real numbers with $0 < \gamma < \beta$ and $\theta > 0$, put
$B = \gamma (n (1 - \gamma / \beta) - 1)$, and assume $\gamma < B$. For $P > 0$ let
$$g(P) = \frac{\beta \theta^n P}{\theta^n + P^n},$$
with real powers, and put
$$P^* = \theta \Bigl(\frac{\beta}{\gamma} - 1\Bigr)^{1 / n}, \qquad
  \omega_0 = \sqrt{B^2 - \gamma^2}, \qquad \tau_c = \frac{\arccos(-\gamma / B)}{\omega_0},$$
with $\arccos$ taking values in $[0, \pi]$. Then there are real numbers $\tau_m$ and $T_m$ and
functions $P_m$ from $\mathbb{R}$ to $\mathbb{R}$, for $m = 0, 1, 2, \dots$, such that:

1. $\tau_m \to \tau_c$ and $T_m \to 2 \pi / \omega_0$ as $m \to \infty$;
2. $P_m \to P^*$ uniformly on $\mathbb{R}$: for every $\varepsilon > 0$ there is $m_0$ with
   $|P_m(t) - P^*| < \varepsilon$ for all $m \ge m_0$ and all real $t$;
3. for every $m$: $\tau_m > 0$ and $T_m > 0$; $P_m(t + T_m) = P_m(t)$ for every real $t$, and no
   number in the open interval $(0, T_m)$ is a period of $P_m$; $P_m$ is not constant;
   $P_m(t) > 0$ for every real $t$; and $P_m$ is differentiable on $\mathbb{R}$ with
   $$P_m'(t) = g\bigl(P_m(t - \tau_m)\bigr) - \gamma P_m(t) \quad \text{for every real } t,$$
   that is, $P_m$ solves the Mackey–Glass equation with maturation delay $\tau_m$.

Here $P_m(t)$ is a density of circulating blood cells, $\beta$ the maximal production rate,
$\theta$ the threshold, $n$ the Hill exponent and $\gamma$ the loss rate; the conclusion says
that nonconstant periodic oscillations bifurcate from the steady state $P^*$ at the critical
delay $\tau_c$. The direction of the bifurcation is not stated.

Source: credited to M. C. Mackey and L. Glass, *Oscillation and chaos in physiological control
systems*, Science 197 (1977), 287–289 (not read; unverified), for the equation and its periodic
oscillations, together with the Hopf bifurcation theorem for retarded functional differential
equations in J. K. Hale and S. M. Verduyn Lunel, *Introduction to Functional Differential
Equations*, Springer, 1993, Section 11.1 (not read; unverified). Neither attribution has been
checked; the exact form above is this file's formulation. -/
theorem_wanted mackey_glass_hopf_periodic_orbits
    (β γ θ n : ℝ) (hγ : 0 < γ) (hβγ : γ < β) (hθ : 0 < θ)
    (hB : γ < γ * (n * (1 - γ / β) - 1)) :
    let prodRate : ℝ → ℝ := fun P => β * θ ^ n * P / (θ ^ n + P ^ n)
    let Pstar := θ * (β / γ - 1) ^ (1 / n)
    let B := γ * (n * (1 - γ / β) - 1)
    let ω₀ := Real.sqrt (B ^ 2 - γ ^ 2)
    let τc := Real.arccos (-γ / B) / ω₀
    ∃ (τs T : ℕ → ℝ) (P : ℕ → ℝ → ℝ),
      Tendsto τs atTop (𝓝 τc) ∧
      Tendsto T atTop (𝓝 (2 * Real.pi / ω₀)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ t : ℝ, |P m t - Pstar| < ε) ∧
      ∀ m : ℕ, 0 < τs m ∧ 0 < T m ∧ Function.Periodic (P m) (T m) ∧
        (∀ T' : ℝ, 0 < T' → T' < T m → ¬ Function.Periodic (P m) T') ∧
        (∃ t₁ t₂ : ℝ, P m t₁ ≠ P m t₂) ∧ (∀ t : ℝ, 0 < P m t) ∧
        ∀ t : ℝ, HasDerivAt (P m) (prodRate (P m (t - τs m)) - γ * P m t) t

end WantedExt.Biology.ImmuneRepertoiresHematopoiesisWanted
