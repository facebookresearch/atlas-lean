/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Recursive, behavioral and random choice

Koopmans's stationary recursive utility theorem, the Kreps–Porteus and Epstein–Zin recursive
preferences theorem, Rabin's calibration theorem, and the Block–Marschak–Falmagne random
utility theorem.

## References

* T. C. Koopmans, Stationary ordinal utility and impatience, Econometrica 28(2) (1960),
  287–309, https://doi.org/10.2307/1907722
* D. M. Kreps and E. L. Porteus, Temporal resolution of uncertainty and dynamic choice theory,
  Econometrica 46(1) (1978), 185–200, https://doi.org/10.2307/1913656
* L. G. Epstein and S. E. Zin, Substitution, risk aversion, and the temporal behavior of
  consumption and asset returns: a theoretical framework, Econometrica 57(4) (1989), 937–969,
  https://doi.org/10.2307/1913778
* M. Rabin, Risk aversion and expected-utility theory: a calibration theorem, Econometrica
  68(5) (2000), 1281–1292, https://doi.org/10.1111/1468-0262.00158
* H. D. Block and J. Marschak, Random orderings and stochastic theories of responses, in
  Contributions to Probability and Statistics, Stanford University Press, 1960, 97–132
* J.-C. Falmagne, A representation theorem for finite random scale systems, Journal of
  Mathematical Psychology 18(1) (1978), 52–72, https://doi.org/10.1016/0022-2496(78)90048-2
* D. L. McFadden, Revealed stochastic preference: a synthesis, working paper, University of
  California, Berkeley, 2003, https://eml.berkeley.edu/wp/mcfadden0603.pdf
* H. Chu, Preference, utility, and Koopmans's contributions to modern macroeconomics,
  ANPEC meeting paper, 2019,
  https://www.anpec.org.br/encontro/2019/submissao/files_I/i1-1ae5cce9b709096b1b86af8488648f2b.pdf
-/

set_option autoImplicit false

namespace WantedExt.Economics.RecursiveBehavioralChoiceWanted

open MeasureTheory

universe u w

/-! ### Koopmans -/

-- Programs with values in X: sequences x 0, x 1, ... (period t + 1 is index t).
private def Programs {m : ℕ} (X : Set (Fin m → ℝ)) : Set (ℕ → Fin m → ℝ) :=
  {x | ∀ t, x t ∈ X}

-- The program (a, y): a first, then y.
private def consProgram {E : Type*} (a : E) (y : ℕ → E) : ℕ → E
  | 0 => a
  | t + 1 => y t

-- The shift of a program: drop the first entry.
private def shiftProgram {E : Type*} (x : ℕ → E) : ℕ → E :=
  fun t => x (t + 1)

-- Koopmans's postulates K1–K5 on a utility function for programs (Koopmans 1960).
private structure KoopmansPostulates {m : ℕ} (X : Set (Fin m → ℝ))
    (U : (ℕ → Fin m → ℝ) → ℝ) : Prop where
  -- K1: continuity for the uniform distance, using the maximum norm on each period.
  k1 : ∀ x ∈ Programs X, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Programs X,
    (∀ t, dist (x t) (y t) ≤ δ) → |U y - U x| < ε
  -- K2: sensitivity.
  k2 : ∃ a ∈ X, ∃ a' ∈ X, ∃ y ∈ Programs X, U (consProgram a y) ≠ U (consProgram a' y)
  -- K3: limited noncomplementarity.
  k3 : ∀ a ∈ X, ∀ a' ∈ X, ∀ y ∈ Programs X, ∀ y' ∈ Programs X,
    (U (consProgram a' y) ≤ U (consProgram a y) ↔
      U (consProgram a' y') ≤ U (consProgram a y')) ∧
    (U (consProgram a y') ≤ U (consProgram a y) ↔
      U (consProgram a' y') ≤ U (consProgram a' y))
  -- K4: stationarity.
  k4 : ∃ a ∈ X, ∀ y ∈ Programs X, ∀ y' ∈ Programs X,
    (U (consProgram a y') ≤ U (consProgram a y) ↔ U y' ≤ U y)
  -- K5: extreme programs.
  k5 : ∃ xl ∈ Programs X, ∃ xu ∈ Programs X, ∀ x ∈ Programs X, U xl ≤ U x ∧ U x ≤ U xu

/-- **Koopmans's stationary recursive utility theorem.** Let $m$ be a natural number and
$X \subseteq \mathbb{R}^m$ a nonempty, compact, convex set. A *program* is a sequence
$x = (x_1, x_2, \dots)$ with every $x_t \in X$; $X^{\mathbb{N}}$ is the set of programs. For a
program $x$ the *shift* is $\sigma x = (x_2, x_3, \dots)$, and for $a \in X$ and a program $y$,
$(a, y)$ is the program $(a, y_1, y_2, \dots)$. On $\mathbb{R}^m$ let
$\lVert v \rVert_\infty = \max_i \lvert v_i \rvert$. Let $U$ be a real-valued function on the
sequences in $\mathbb{R}^m$ satisfying, with $a, a'$ ranging over $X$ and $x, y, y'$ over
programs:

- **K1 (continuity)** for every program $x$ and every $\varepsilon > 0$ there is
  $\delta > 0$ such that $\lvert U(y) - U(x) \rvert < \varepsilon$ for every program $y$ with
  $\lVert x_t - y_t \rVert_\infty \le \delta$ for all $t$;
- **K2 (sensitivity)** $U(a, y) \ne U(a', y)$ for some $a, a', y$;
- **K3 (limited noncomplementarity)** $U(a, y) \ge U(a', y) \iff U(a, y') \ge U(a', y')$,
  and $U(a, y) \ge U(a, y') \iff U(a', y) \ge U(a', y')$, for all $a, a', y, y'$;
- **K4 (stationarity)** there is $\bar{a} \in X$ with
  $U(\bar{a}, y) \ge U(\bar{a}, y') \iff U(y) \ge U(y')$ for all programs $y, y'$;
- **K5 (extreme programs)** there are programs $\underline{x}, \overline{x}$ with
  $U(\underline{x}) \le U(x) \le U(\overline{x})$ for every program $x$.

Koopmans (1960, Postulates P1–P5 and p. 292; not read; unverified) states that a utility
function for programs satisfying his five postulates can be written as
$U(x) = V(u(x_1), U(\sigma x))$ with an aggregator $V$ increasing in both arguments. The
statement to prove here: there are a function $u\colon \mathbb{R}^m \to \mathbb{R}$, continuous
on $X$ and taking two different values on $X$, and a function
$V\colon \mathbb{R}^2 \to \mathbb{R}$, continuous on $u(X) \times U(X^{\mathbb{N}})$, with
$r \mapsto V(r, s)$ strictly increasing on $u(X)$ for every $s \in U(X^{\mathbb{N}})$ and
$s \mapsto V(r, s)$ strictly increasing on $U(X^{\mathbb{N}})$ for every $r \in u(X)$, such that
$U(x) = V(u(x_1), U(\sigma x))$ for every program $x$.

Source: Tjalling C. Koopmans, *Stationary ordinal utility and impatience*, Econometrica 28(2),
1960, pp. 287–309, https://doi.org/10.2307/1907722, Postulates P1–P5 (the five postulates, K1–K5
here) and p. 292 (the aggregator $V$ of the recursive form) (not read; unverified). These places
are the ones given in Hugo Chu, *Preference, utility, and Koopmans's contributions to modern
macroeconomics*, ANPEC meeting paper, 2019,
https://www.anpec.org.br/encontro/2019/submissao/files_I/i1-1ae5cce9b709096b1b86af8488648f2b.pdf,
Section 3. -/
public theorem_wanted koopmans_stationary_recursive_utility (m : ℕ) (X : Set (Fin m → ℝ))
    (U : (ℕ → Fin m → ℝ) → ℝ) :
    X.Nonempty → IsCompact X → Convex ℝ X → KoopmansPostulates X U →
    ∃ u : (Fin m → ℝ) → ℝ, ContinuousOn u X ∧ (∃ a ∈ X, ∃ a' ∈ X, u a ≠ u a') ∧
      ∃ V : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry V) ((u '' X) ×ˢ (U '' Programs X)) ∧
        (∀ r ∈ u '' X, StrictMonoOn (V r) (U '' Programs X)) ∧
        (∀ s ∈ U '' Programs X, StrictMonoOn (fun r => V r s) (u '' X)) ∧
        ∀ x ∈ Programs X, U x = V (u (x 0)) (U (shiftProgram x))

/-! ### Kreps–Porteus temporal lotteries and Epstein–Zin recursive preferences -/

-- Outcome space of temporal lotteries, with periods indexed backwards: index k is the period
-- T - k. Outcome Z 0 = Z 0 and Outcome Z (k + 1) = Z (k + 1) × (Outcome Z k → ℝ).
private def Outcome (Z : ℕ → Type u) : ℕ → Type u
  | 0 => Z 0
  | k + 1 => Z (k + 1) × (Outcome Z k → ℝ)

-- p is a simple lottery: nonnegative, vanishing off a finite set on which it sums to one.
private def IsSimpleLottery {Y : Type*} (p : Y → ℝ) : Prop :=
  (∀ y, 0 ≤ p y) ∧ ∃ t : Finset Y, (∀ y ∉ t, p y = 0) ∧ ∑ y ∈ t, p y = 1

-- p is a temporal lottery: a simple lottery whose continuation lotteries are again
-- temporal lotteries.
private def IsTL (Z : ℕ → Type u) : (k : ℕ) → (Outcome Z k → ℝ) → Prop
  | 0, p => IsSimpleLottery p
  | k + 1, p => IsSimpleLottery p ∧ ∀ zd : Outcome Z (k + 1), p zd ≠ 0 → IsTL Z k zd.2

-- Pointwise mixture a p + (1 - a) q.
private def mixLottery {Y : Type*} (a : ℝ) (p q : Y → ℝ) : Y → ℝ :=
  fun y => a * p y + (1 - a) * q y

-- Expectation of V under p.
private noncomputable def expectation {Y : Type*} (p V : Y → ℝ) : ℝ :=
  ∑ᶠ y, p y * V y

open Classical in
-- Degenerate lottery at y.
private noncomputable def dirac {Y : Type*} (y : Y) : Y → ℝ :=
  fun y' => if y' = y then 1 else 0

-- Axioms KP1–KP4 on relations R k over temporal lotteries, k < T (Kreps–Porteus 1978).
private structure KPAxioms (Z : ℕ → Type u) (T : ℕ)
    (R : (k : ℕ) → (Outcome Z k → ℝ) → (Outcome Z k → ℝ) → Prop) : Prop where
  -- KP1: weak order.
  kp1 : ∀ k < T, (∀ p q, IsTL Z k p → IsTL Z k q → R k p q ∨ R k q p) ∧
    ∀ p q r, IsTL Z k p → IsTL Z k q → IsTL Z k r → R k p q → R k q r → R k p r
  -- KP2: continuity.
  kp2 : ∀ k < T, ∀ p q r, IsTL Z k p → IsTL Z k q → IsTL Z k r →
    (R k p q ∧ ¬ R k q p) → (R k q r ∧ ¬ R k r q) →
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ b ∈ Set.Ioo (0 : ℝ) 1,
      (R k (mixLottery a p r) q ∧ ¬ R k q (mixLottery a p r)) ∧
      (R k q (mixLottery b p r) ∧ ¬ R k (mixLottery b p r) q)
  -- KP3: independence.
  kp3 : ∀ k < T, ∀ p q r, IsTL Z k p → IsTL Z k q → IsTL Z k r →
    (R k p q ∧ ¬ R k q p) → ∀ a ∈ Set.Ioc (0 : ℝ) 1,
      R k (mixLottery a p r) (mixLottery a q r) ∧ ¬ R k (mixLottery a q r) (mixLottery a p r)
  -- KP4: temporal consistency.
  kp4 : ∀ k, k + 1 < T → ∀ (z : Z (k + 1)) (d d' : Outcome Z k → ℝ), IsTL Z k d →
    IsTL Z k d' →
    (R (k + 1) (dirac (Y := Outcome Z (k + 1)) (z, d)) (dirac (Y := Outcome Z (k + 1)) (z, d'))
      ↔ R k d d')

-- The set of expected continuation utilities E_d[U k] over temporal lotteries d.
private def continuationValues (Z : ℕ → Type u) (U : (k : ℕ) → Outcome Z k → ℝ) (k : ℕ) :
    Set ℝ :=
  {r | ∃ d : Outcome Z k → ℝ, IsTL Z k d ∧ r = expectation d (U k)}

-- Recursive expected utility representation (U, v) of the family R.
private def IsRecursiveEURep (Z : ℕ → Type u) (T : ℕ)
    (R : (k : ℕ) → (Outcome Z k → ℝ) → (Outcome Z k → ℝ) → Prop)
    (U : (k : ℕ) → Outcome Z k → ℝ) (v : (k : ℕ) → Z (k + 1) → ℝ → ℝ) : Prop :=
  (∀ k < T, ∀ p q, IsTL Z k p → IsTL Z k q →
    (R k p q ↔ expectation q (U k) ≤ expectation p (U k))) ∧
  ∀ k, k + 1 < T → (∀ z, StrictMonoOn (v k z) (continuationValues Z U k)) ∧
    ∀ (z : Z (k + 1)) (d : Outcome Z k → ℝ), IsTL Z k d →
      U (k + 1) (z, d) = v k z (expectation d (U k))

-- R (k + 1) weakly prefers early resolution of uncertainty.
private def PrefersEarlyResolution (Z : ℕ → Type u)
    (R : (k : ℕ) → (Outcome Z k → ℝ) → (Outcome Z k → ℝ) → Prop) (k : ℕ) : Prop :=
  ∀ (z : Z (k + 1)) (d d' : Outcome Z k → ℝ), IsTL Z k d → IsTL Z k d' →
    ∀ a ∈ Set.Icc (0 : ℝ) 1,
      R (k + 1) (mixLottery a (dirac (Y := Outcome Z (k + 1)) (z, d))
          (dirac (Y := Outcome Z (k + 1)) (z, d')))
        (dirac (Y := Outcome Z (k + 1)) (z, mixLottery a d d'))

-- The Epstein–Zin aggregate [(1 - β) c ^ ρ + β (∫ U ^ α dm) ^ (ρ / α)] ^ (1 / ρ).
private noncomputable def epsteinZinAggregate {D : Type*} [MeasurableSpace D] (β ρ α c : ℝ)
    (m : Measure D) (U : D → ℝ) : ℝ :=
  ((1 - β) * c ^ ρ + β * (∫ e, U e ^ α ∂m) ^ (ρ / α)) ^ (1 / ρ)

/-- **Epstein–Zin and Kreps–Porteus recursive preferences theorem.**

*Finite horizon.* Let $T$ be a natural number and $Z_0, Z_1, Z_2, \dots$ sets; the index $k$
stands for the period $T - k$, so $Z_k$ is the set of consumptions $k$ periods before the
last period. A *simple lottery* on a set $Y$ is a function $p\colon Y \to \mathbb{R}$ with
$p \ge 0$ that vanishes outside some finite set $t \subseteq Y$ with
$\sum_{y \in t} p(y) = 1$; for $p, q\colon Y \to \mathbb{R}$ and $a \in \mathbb{R}$ the
mixture $a p + (1-a) q$ is taken pointwise, $\delta_y$ is the function equal to $1$ at $y$
and $0$ elsewhere, and $E_p[V] = \sum_{y \in Y} p(y) V(y)$ for $V\colon Y \to \mathbb{R}$
(a finite sum for a simple lottery $p$). Define the outcome sets $O_0 = Z_0$ and
$O_{k+1} = Z_{k+1} \times \mathbb{R}^{O_k}$, and the sets of *temporal lotteries*
$\mathcal{D}_k \subseteq \mathbb{R}^{O_k}$: $\mathcal{D}_0$ is the set of simple lotteries
on $O_0$, and $\mathcal{D}_{k+1}$ is the set of simple lotteries $p$ on $O_{k+1}$ such that
$d \in \mathcal{D}_k$ whenever $p(z, d) \ne 0$. Let $\succsim_k$ be a binary relation on
$\mathbb{R}^{O_k}$ for every $k$, with asymmetric part $\succ_k$. The axioms are:

- **KP1** for $k < T$, $\succsim_k$ is complete and transitive on $\mathcal{D}_k$;
- **KP2** for $k < T$ and $p, q, r \in \mathcal{D}_k$ with $p \succ_k q \succ_k r$ there are
  $a, b \in (0,1)$ with $a p + (1-a) r \succ_k q \succ_k b p + (1-b) r$;
- **KP3** for $k < T$, $p, q, r \in \mathcal{D}_k$ with $p \succ_k q$, and $a \in (0,1]$:
  $a p + (1-a) r \succ_k a q + (1-a) r$;
- **KP4** for $k + 1 < T$, $z \in Z_{k+1}$ and $d, d' \in \mathcal{D}_k$:
  $\delta_{(z,d)} \succsim_{k+1} \delta_{(z,d')} \iff d \succsim_k d'$.

A *recursive expected utility representation* of $(\succsim_k)$ is a pair of families of
functions $U_k\colon O_k \to \mathbb{R}$ and $u_k\colon Z_{k+1} \times \mathbb{R} \to
\mathbb{R}$ such that $p \succsim_k q \iff E_p[U_k] \ge E_q[U_k]$ for $k < T$ and
$p, q \in \mathcal{D}_k$, and, for $k + 1 < T$, every $u_k(z, \cdot)$ is strictly increasing on
$I_k = \{E_d[U_k] : d \in \mathcal{D}_k\}$ and $U_{k+1}(z, d) = u_k(z, E_d[U_k])$ for all
$z \in Z_{k+1}$ and $d \in \mathcal{D}_k$. For $k + 1 < T$, $\succsim_{k+1}$ *weakly prefers early
resolution of uncertainty* if
$a\,\delta_{(z,d)} + (1-a)\,\delta_{(z,d')} \succsim_{k+1} \delta_{(z,\ a d + (1-a) d')}$
for all $z \in Z_{k+1}$, $d, d' \in \mathcal{D}_k$ and $a \in [0,1]$.

*Infinite horizon.* Let $D$ be a compact metric space with its Borel $\sigma$-algebra, let
$\mathcal{M}(D)$ be the space of Borel probability measures on $D$ with the topology of weak
convergence, let $\underline{c}, \overline{c}$ be real numbers, $C = [\underline{c},
\overline{c}]$, and let $\psi\colon D \to C \times \mathcal{M}(D)$ be a homeomorphism. Let
$\beta, \rho, \alpha$ be real numbers. Write $(c_d, m_d) = \psi(d)$.

Kreps and Porteus (1978, Sections 3–5; not read; unverified) state that KP1–KP4 characterize
recursive expected utility representations and relate a preference for early resolution of
uncertainty to convexity of $u_k(z, \cdot)$, and Epstein and Zin (1989, Section 3 and the
appendices; not read; unverified) state the existence of recursive utility functions of this
form. The statement to prove here:

1. if $T \ge 1$ and $Z_k$ is nonempty for every $k < T$, then $(\succsim_k)$ satisfies
   KP1–KP4 if and only if it has a recursive expected utility representation;
2. if moreover $(U_k, u_k)$ is a recursive expected utility representation and
   $k + 1 < T$, then $\succsim_{k+1}$ weakly prefers early resolution of uncertainty if and
   only if, for every $z \in Z_{k+1}$, $I_k$ is convex and $u_k(z, \cdot)$ is convex on $I_k$;
3. if $0 < \underline{c} \le \overline{c}$, $0 < \beta < 1$, $\rho \ne 0$, $\rho < 1$,
   $\alpha \ne 0$ and $\alpha < 1$, then there is exactly one continuous function
   $W\colon D \to \mathbb{R}$ with $W(d) > 0$ and
   $$W(d) = \Big[ (1-\beta)\,c_d^{\rho} + \beta \Big( \int_D W^{\alpha}\,dm_d
   \Big)^{\rho/\alpha} \Big]^{1/\rho}$$
   for every $d \in D$, and every continuous positive $W$ satisfying this equation takes
   values in $C$.

Sources: David M. Kreps and Evan L. Porteus, *Temporal resolution of uncertainty and dynamic
choice theory*, Econometrica 46(1), 1978, pp. 185–200, https://doi.org/10.2307/1913656,
Section 3 (temporal consistency and the recursive representation) and Section 4 (the
formulation on temporal lotteries) for part 1, and Section 5 (preference for early or late
resolution of uncertainty) for part 2 (not read; unverified); Larry G. Epstein and Stanley
E. Zin, *Substitution, risk aversion, and the temporal behavior of consumption and asset
returns: a theoretical framework*, Econometrica 57(4), 1989, pp. 937–969,
https://doi.org/10.2307/1913778, Section 3 and the appendices (recursive utility functions
and their existence) for part 3 (not read; unverified). -/
public theorem_wanted epstein_zin_kreps_porteus_recursive_preferences (Z : ℕ → Type u)
    (T : ℕ) (R : (k : ℕ) → (Outcome Z k → ℝ) → (Outcome Z k → ℝ) → Prop)
    (D : Type w) [MetricSpace D] [CompactSpace D] [MeasurableSpace D] [BorelSpace D]
    (cl ch β ρ α : ℝ) (ψ : D ≃ₜ (Set.Icc cl ch × ProbabilityMeasure D)) :
    ((∀ k < T, Nonempty (Z k)) → 1 ≤ T →
      (KPAxioms Z T R ↔ ∃ (U : (k : ℕ) → Outcome Z k → ℝ) (v : (k : ℕ) → Z (k + 1) → ℝ → ℝ),
        IsRecursiveEURep Z T R U v) ∧
      ∀ (U : (k : ℕ) → Outcome Z k → ℝ) (v : (k : ℕ) → Z (k + 1) → ℝ → ℝ),
        IsRecursiveEURep Z T R U v → ∀ k, k + 1 < T →
          (PrefersEarlyResolution Z R k ↔
            ∀ z, ConvexOn ℝ (continuationValues Z U k) (v k z))) ∧
    (0 < cl → cl ≤ ch → 0 < β → β < 1 → ρ ≠ 0 → ρ < 1 → α ≠ 0 → α < 1 →
      (∃! W : D → ℝ, Continuous W ∧ (∀ d, 0 < W d) ∧ ∀ d,
        W d = epsteinZinAggregate β ρ α ((ψ d).1 : ℝ) ((ψ d).2 : Measure D) W) ∧
      ∀ W : D → ℝ, Continuous W → (∀ d, 0 < W d) →
        (∀ d, W d = epsteinZinAggregate β ρ α ((ψ d).1 : ℝ) ((ψ d).2 : Measure D) W) →
        ∀ d, W d ∈ Set.Icc cl ch)

/-! ### Rabin -/

/-- **Rabin's calibration theorem.** Let $u\colon \mathbb{R} \to \mathbb{R}$ be strictly
increasing and concave, and let $\ell, g$ be real numbers with $0 < \ell < g \le 2\ell$.
Suppose that the 50-50 gamble lose $\ell$, gain $g$ is rejected at every wealth level:
$\tfrac12 u(w - \ell) + \tfrac12 u(w + g) < u(w)$ for every $w \in \mathbb{R}$. Let $k$ be a
positive integer. Rabin (2000, Appendix, the Theorem and the proof of the Corollary; not read;
unverified) states that rejecting the gamble lose $\ell$, gain $g$ at every wealth level forces
the rejection of much larger 50-50 gambles. The statement to prove here:

1. for every positive integer $m$ with
   $$2 \sum_{i=1}^{k} \Big( \frac{g}{\ell} \Big)^{i-1} > \sum_{i=0}^{m+1}
   \Big( \frac{\ell}{g} \Big)^{i},$$
   the 50-50 gamble lose $2k\ell$, gain $mg$ is rejected at every wealth level:
   $\tfrac12 u(w - 2k\ell) + \tfrac12 u(w + mg) < u(w)$ for every $w \in \mathbb{R}$;
2. if $2 \sum_{i=1}^{k} (g/\ell)^{i-1} \ge g/(g - \ell)$, then
   $\tfrac12 u(w - 2k\ell) + \tfrac12 u(w + G) < u(w)$ for every $w \in \mathbb{R}$ and every
   $G > 0$.

Source: Matthew Rabin, *Risk aversion and expected-utility theory: a calibration theorem*,
Econometrica 68(5), 2000, pp. 1281–1292, https://doi.org/10.1111/1468-0262.00158, Appendix,
Theorem, part 1 (the lower bound on utility losses, under $g \le 2\ell$) and the proof of the
Corollary (the inequality between the loss and gain bounds) (not read; unverified). -/
public theorem_wanted rabin_calibration (u : ℝ → ℝ) (l g : ℝ) (k : ℕ) :
    StrictMono u → ConcaveOn ℝ Set.univ u → 0 < l → l < g → g ≤ 2 * l →
    (∀ w : ℝ, 1 / 2 * u (w - l) + 1 / 2 * u (w + g) < u w) → 0 < k →
    (∀ m : ℕ, 0 < m →
      (∑ i ∈ Finset.range (m + 2), (l / g) ^ i) < 2 * (∑ i ∈ Finset.range k, (g / l) ^ i) →
      ∀ w : ℝ, 1 / 2 * u (w - 2 * (k : ℝ) * l) + 1 / 2 * u (w + (m : ℝ) * g) < u w) ∧
    (g / (g - l) ≤ 2 * (∑ i ∈ Finset.range k, (g / l) ^ i) →
      ∀ w G : ℝ, 0 < G → 1 / 2 * u (w - 2 * (k : ℝ) * l) + 1 / 2 * u (w + G) < u w)

/-! ### Random utility -/

-- p is a random choice rule: on each nonempty menu, nonnegative and summing to one.
private def IsRandomChoiceRule {X : Type*} (p : X → Finset X → ℝ) : Prop :=
  ∀ A : Finset X, A.Nonempty → (∀ x ∈ A, 0 ≤ p x A) ∧ ∑ x ∈ A, p x A = 1

-- p is a random utility rule: a probability π on rankings r (bijections onto ranks, lower
-- rank is better) with p x A the π-probability that x is ranked above all of A.
private def IsRandomUtilityRule {X : Type*} [Fintype X] (p : X → Finset X → ℝ) : Prop :=
  ∃ π : (X ≃ Fin (Fintype.card X)) → ℝ, (∀ r, 0 ≤ π r) ∧ ∑ᶠ r, π r = 1 ∧
    ∀ A : Finset X, A.Nonempty → ∀ x ∈ A,
      p x A = ∑ᶠ (r : X ≃ Fin (Fintype.card X)) (_ : ∀ y ∈ A, y ≠ x → r x < r y), π r

-- The Block–Marschak polynomial of p at x and A.
private def blockMarschak {X : Type*} [Fintype X] [DecidableEq X] (p : X → Finset X → ℝ)
    (x : X) (A : Finset X) : ℝ :=
  ∑ B ∈ (Finset.univ : Finset X).powerset.filter (fun B => A ⊆ B),
    (-1 : ℝ) ^ (B \ A).card * p x B

/-- **Block–Marschak–Falmagne random utility theorem.** Let $X$ be a finite nonempty set with
$n$ elements. A *random choice rule* is a function $p$ assigning a real number $p(x, A)$ to
every $x \in X$ and every subset $A \subseteq X$ such that, for every nonempty $A$,
$p(x, A) \ge 0$ for $x \in A$ and $\sum_{x \in A} p(x, A) = 1$. It is a *random utility rule*
if there is a function $\pi \ge 0$ on the set of bijections $r\colon X \to \{0, 1, \dots,
n-1\}$ (rankings, a lower rank being better) with $\sum_r \pi(r) = 1$ such that, for every
nonempty $A \subseteq X$ and every $x \in A$, $p(x, A)$ is the sum of $\pi(r)$ over the
rankings $r$ with $r(x) < r(y)$ for every $y \in A \setminus \{x\}$. Let $p$ be a random
choice rule. Then $p$ is a random utility rule if and only if
$$q(x, A) = \sum_{B \subseteq X,\ A \subseteq B} (-1)^{\lvert B \setminus A \rvert}\,
p(x, B) \ge 0$$
for every nonempty $A \subseteq X$ and every $x \in A$.

Sources: Daniel L. McFadden, *Revealed stochastic preference: a synthesis*, working paper,
University of California, Berkeley, 2003, https://eml.berkeley.edu/wp/mcfadden0603.pdf,
Theorem 3.3, equivalence of conditions (a) and (f), with Remarks 3.4 (the statement, for finite
$X$ when the menus form a net, as the family of all nonempty menus does); Jean-Claude Falmagne,
*A representation theorem for finite random scale systems*, Journal of Mathematical Psychology
18(1), 1978, pp. 52–72, https://doi.org/10.1016/0022-2496(78)90048-2, Theorem 4 with Lemmas 1, 2
and 4 (the construction of the probability on rankings, for sufficiency), as McFadden's proof of
Theorem 3.3 cites them (not read; unverified). -/
public theorem_wanted block_marschak_falmagne_random_utility {X : Type*} [Fintype X]
    [DecidableEq X] [Nonempty X] (p : X → Finset X → ℝ) :
    IsRandomChoiceRule p →
    (IsRandomUtilityRule p ↔ ∀ A : Finset X, A.Nonempty → ∀ x ∈ A, 0 ≤ blockMarschak p x A)

end WantedExt.Economics.RecursiveBehavioralChoiceWanted
