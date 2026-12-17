/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Infinite, discontinuous and supermodular games

Statements of the equilibrium existence theorems of Glicksberg, Dasgupta and Maskin, Reny,
Milgrom and Roberts, and Rosen for strategic games with infinite strategy sets.
-/

set_option autoImplicit false

namespace WantedExt.GameTheory.ContinuousDiscontinuousSupermodularGamesWanted

open MeasureTheory

-- Pure Nash equilibrium on the strategy sets `K i`: `s i ∈ K i` for every `i`, and no player
-- gains by a unilateral deviation `x ∈ K i`.
private def IsPureNashOn {ι : Type*} [DecidableEq ι] {E : ι → Type*} (K : ∀ i, Set (E i))
    (u : ι → (∀ i, E i) → ℝ) (s : ∀ i, E i) : Prop :=
  (∀ i, s i ∈ K i) ∧ ∀ i, ∀ x ∈ K i, u i (Function.update s i x) ≤ u i s

-- Quasiconcavity in own strategy: the upper level sets in the own coordinate are convex.
private def IsQuasiconcaveInOwn {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] (K : ∀ i, Set (E i))
    (u : ι → (∀ i, E i) → ℝ) : Prop :=
  ∀ i, ∀ s : ∀ j, E j, (∀ j, s j ∈ K j) → ∀ α : ℝ,
    Convex ℝ {x | x ∈ K i ∧ α ≤ u i (Function.update s i x)}

-- The profile space with the product topology and the Borel σ-algebra of that topology.
private def BorelProfile {ι : Type*} (S : ι → Type*) : Type _ := ∀ i, S i

-- The product topology on the profile space.
private instance instTopologicalSpaceBorelProfile {ι : Type*} (S : ι → Type*)
    [∀ i, TopologicalSpace (S i)] : TopologicalSpace (BorelProfile S) :=
  inferInstanceAs (TopologicalSpace (∀ i, S i))

-- The Borel σ-algebra of the product topology.
private noncomputable instance instMeasurableSpaceBorelProfile {ι : Type*} (S : ι → Type*)
    [∀ i, TopologicalSpace (S i)] : MeasurableSpace (BorelProfile S) :=
  borel (BorelProfile S)

-- `μ` is a regular Borel probability measure on the profile space that agrees with the
-- product of the `σ i` on measurable rectangles.
private def IsRegularProduct {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ i, TopologicalSpace (S i)] [∀ i, MeasurableSpace (S i)] (σ : ∀ i, Measure (S i))
    (μ : Measure (BorelProfile S)) : Prop :=
  μ.Regular ∧ IsProbabilityMeasure μ ∧
    ∀ B : ∀ i, Set (S i), (∀ i, MeasurableSet (B i)) →
      μ (Set.pi Set.univ B : Set (∀ i, S i)) = ∏ i, σ i (B i)

open Classical in
-- The mixed payoff: the integral of `u i` against a chosen regular product (zero if none).
private noncomputable def mixedPayoff {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ i, TopologicalSpace (S i)] [∀ i, MeasurableSpace (S i)] (u : ι → (∀ i, S i) → ℝ)
    (σ : ∀ i, Measure (S i)) (i : ι) : ℝ :=
  if h : ∃ μ, IsRegularProduct σ μ then integral h.choose (fun s => u i s) else 0

-- Mixed Nash equilibrium in regular Borel probability measures.
private def IsMixedNash {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, TopologicalSpace (S i)] [∀ i, MeasurableSpace (S i)] (u : ι → (∀ i, S i) → ℝ)
    (σ : ∀ i, ProbabilityMeasure (S i)) : Prop :=
  (∀ i, (σ i : Measure (S i)).Regular) ∧
    (∃ μ, IsRegularProduct (fun j => (σ j : Measure (S j))) μ) ∧
    ∀ i, ∀ τ : ProbabilityMeasure (S i), (τ : Measure (S i)).Regular →
      mixedPayoff u (fun j => (Function.update σ i τ j : Measure (S j))) i ≤
        mixedPayoff u (fun j => (σ j : Measure (S j))) i

/-- **Debreu–Glicksberg–Fan theorem.** Glicksberg (1952, the fixed-point Theorem, p. 170, and
Section 2, pp. 172–173; not read; unverified) states that a correspondence with nonempty convex
values and closed graph from a nonempty compact convex subset of a Hausdorff locally convex space
into that subset has a fixed point, and that a game with compact Hausdorff strategy spaces and
continuous payoffs has a mixed Nash equilibrium. Fan (1952, Theorem 1, p. 122, and Theorem 2,
p. 125; not read; unverified) states the same fixed-point theorem and a result from which, applied
to the graphs of the best-reply correspondences, a game with nonempty compact convex strategy sets
in Hausdorff locally convex spaces and continuous payoffs quasiconcave in the own strategy has a
pure Nash equilibrium. Debreu (1952, Section 2, Theorem, p. 888; not read; unverified) states an
existence theorem that gives this pure equilibrium for strategy sets in Euclidean spaces.

The statement to prove here: let $N$ be a finite set of players. Let $F$ and every $E_i$, $i \in N$,
be Hausdorff locally convex real topological vector spaces, and let every $S_i$ be a nonempty
compact Hausdorff space with its Borel $\sigma$-algebra. For a profile $s = (s_j)_{j \in N}$ and a
strategy $x$ of player $i$ write $(x, s_{-i})$ for the profile that replaces the $i$-th coordinate
of $s$ by $x$.

1. (Fan–Glicksberg fixed point.) Let $K \subseteq F$ be nonempty, compact and convex, and let
   $\Phi$ assign to every $x \in F$ a set $\Phi(x) \subseteq F$ such that for every $x \in K$
   the set $\Phi(x)$ is nonempty, convex and contained in $K$, and such that the graph
   $\lbrace (x, y) : x \in K,\ y \in \Phi(x) \rbrace$ is closed in $F \times F$. Then some
   $x \in K$ satisfies $x \in \Phi(x)$.
2. (Pure equilibrium.) Let every $K_i \subseteq E_i$ be nonempty, compact and convex, put
   $K = \prod_j K_j$, and let every payoff $u_i \colon \prod_j E_j \to \mathbb{R}$ be continuous
   on $K$ and quasiconcave in the own strategy: for every $s \in K$ and every
   $\alpha \in \mathbb{R}$ the set $\lbrace x \in K_i : u_i(x, s_{-i}) \ge \alpha \rbrace$ is
   convex. Then there is a pure Nash equilibrium: a profile $s \in K$ with
   $u_i(x, s_{-i}) \le u_i(s)$ for every player $i$ and every $x \in K_i$.
3. (Mixed equilibrium.) Give $S = \prod_j S_j$ the product topology and the Borel
   $\sigma$-algebra of that topology, and let every $u_i \colon S \to \mathbb{R}$ be continuous.
   Then there are Borel probability measures $\sigma_i$ on $S_i$ forming a mixed Nash
   equilibrium: every $\sigma_i$ is regular; some regular Borel probability measure $\mu$ on $S$
   satisfies $\mu(\prod_j B_j) = \prod_j \sigma_j(B_j)$ for all Borel sets $B_j \subseteq S_j$;
   and $U_i(\tau, \sigma_{-i}) \le U_i(\sigma)$ for every player $i$ and every regular Borel
   probability measure $\tau$ on $S_i$. Here, for a family $\rho = (\rho_j)_j$ of measures,
   $U_i(\rho) = \int_S u_i \, d\mu$ for a fixed choice of a regular Borel probability measure
   $\mu$ on $S$ with $\mu(\prod_j B_j) = \prod_j \rho_j(B_j)$ for all Borel $B_j$, and
   $U_i(\rho) = 0$ when no such $\mu$ exists; this value $0$ is a convention of this
   formalization, and it never applies to the equilibrium profile itself.

Sources: I. L. Glicksberg, *A Further Generalization of the Kakutani Fixed Point Theorem, with
Application to Nash Equilibrium Points*, *Proceedings of the American Mathematical Society*
3(1):170–174, 1952, https://doi.org/10.1090/s0002-9939-1952-0046638-5, the fixed-point Theorem,
p. 170 (clause 1), and Section 2, pp. 172–173 (clause 3) (not read; unverified). Ky Fan,
*Fixed-point and minimax theorems in locally convex topological linear spaces*, *Proceedings of
the National Academy of Sciences* 38(2):121–126, 1952, https://doi.org/10.1073/pnas.38.2.121,
Theorem 1, p. 122 (clause 1), and Theorem 2, p. 125 (clause 2, via the graphs of the best-reply
correspondences) (not read; unverified). Gerard Debreu, *A Social Equilibrium Existence
Theorem*, *Proceedings of the National Academy of Sciences* 38(10):886–893, 1952,
https://doi.org/10.1073/pnas.38.10.886, Section 2, Theorem, p. 888 (clause 2 for Euclidean
strategy sets) (not read; unverified). -/
public theorem_wanted glicksberg_continuous_game_equilibrium_existence
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
    (E : ι → Type*) [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)]
    [∀ i, ContinuousSMul ℝ (E i)] [∀ i, LocallyConvexSpace ℝ (E i)] [∀ i, T2Space (E i)]
    (S : ι → Type*) [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]
    [∀ i, T2Space (S i)] [∀ i, Nonempty (S i)] [∀ i, MeasurableSpace (S i)]
    [∀ i, BorelSpace (S i)] :
    (∀ (K : Set F) (Φ : F → Set F), K.Nonempty → IsCompact K → Convex ℝ K →
      (∀ x ∈ K, (Φ x).Nonempty ∧ Φ x ⊆ K ∧ Convex ℝ (Φ x)) →
      IsClosed {p : F × F | p.1 ∈ K ∧ p.2 ∈ Φ p.1} → ∃ x ∈ K, x ∈ Φ x) ∧
    (∀ (K : ∀ i, Set (E i)) (u : ι → (∀ i, E i) → ℝ),
      (∀ i, (K i).Nonempty ∧ IsCompact (K i) ∧ Convex ℝ (K i)) →
      (∀ i, ContinuousOn (u i) (Set.univ.pi K)) → IsQuasiconcaveInOwn K u →
      ∃ s, IsPureNashOn K u s) ∧
    (∀ u : ι → (∀ i, S i) → ℝ, (∀ i, Continuous (u i)) →
      ∃ σ : ∀ i, ProbabilityMeasure (S i), IsMixedNash u σ)

-- Graph continuity: every payoff can be made continuous by a selection of the own strategy
-- that depends only on the other players' strategies.
private def IsGraphContinuous {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] (K : ∀ i, Set (E i)) (u : ι → (∀ i, E i) → ℝ) : Prop :=
  ∀ i, ∀ t : ∀ j, E j, (∀ j, t j ∈ K j) → ∃ F : (∀ j, E j) → E i,
    (∀ s s' : ∀ j, E j, (∀ j, j ≠ i → s j = s' j) → F s = F s') ∧
    (∀ s : ∀ j, E j, (∀ j, s j ∈ K j) → F s ∈ K i) ∧ F t = t i ∧
    ContinuousWithinAt (fun s => u i (Function.update s i (F s))) (Set.univ.pi K) t

-- The box of profiles with coordinates in the intervals `[a j, b j]`.
private def intervalBox {ι : Type*} (a b : ι → ℝ) : Set (ι → ℝ) :=
  Set.univ.pi fun j => Set.Icc (a j) (b j)

/-- **Dasgupta–Maskin theorem.** Dasgupta and Maskin (1986, Theorems 1 and 5; not read; unverified)
state that a game with nonempty compact convex strategy sets in Euclidean spaces and upper
semicontinuous, graph continuous payoffs quasiconcave in the own strategy has a pure Nash
equilibrium, and that a game with compact interval strategy sets and bounded payoffs that are
continuous away from finitely many curves on which one strategy is a continuous injective function
of another, whose sum is upper semicontinuous and which are weakly lower semicontinuous in the own
strategy, has a mixed Nash equilibrium. Reny (2020, Section 5, pp. 455–456; not read; unverified)
states the mixed-strategy result in an exposition.

The statement to prove here: let $N$ be a finite set of players, and for a profile $s$ and a
strategy $x$ of player $i$ write $(x, s_{-i})$ for the profile that replaces the $i$-th coordinate
of $s$ by $x$.

1. (Pure strategies.) For every player $i$ let $K_i \subseteq \mathbb{R}^{m_i}$ be nonempty,
   compact and convex, put $K = \prod_j K_j$, and let every payoff
   $u_i \colon \prod_j \mathbb{R}^{m_j} \to \mathbb{R}$ be upper semicontinuous on $K$,
   quasiconcave in the own strategy (for every $s \in K$ and $\alpha \in \mathbb{R}$ the set
   $\lbrace x \in K_i : u_i(x, s_{-i}) \ge \alpha \rbrace$ is convex) and graph continuous: for
   every player $i$ and every $\bar s \in K$ there is a map $F_i$ from profiles to
   $\mathbb{R}^{m_i}$ that depends only on the coordinates $j \ne i$, maps $K$ into $K_i$ and
   satisfies $F_i(\bar s) = \bar s_i$, such that $s \mapsto u_i(F_i(s), s_{-i})$, restricted to
   $K$, is continuous at $\bar s$. Then there is a pure Nash equilibrium: a profile $s \in K$
   with $u_i(x, s_{-i}) \le u_i(s)$ for every player $i$ and every $x \in K_i$.
2. (Mixed strategies.) Let $a_i < b_i$ be real numbers, put
   $B = \prod_j [a_j, b_j] \subseteq \mathbb{R}^N$, and let $u_i \colon \mathbb{R}^N \to
   \mathbb{R}$ be Borel measurable payoffs, bounded on $B$. For every player $i$ let finitely
   many continuous injective maps $f^d_{ij} \colon \mathbb{R} \to \mathbb{R}$, $j \ne i$,
   $d < D_i$, be given such that $u_i$, restricted to $B$, is continuous at every $s \in B$
   outside $S^{\ast}(i) = \lbrace s : s_j = f^d_{ij}(s_i) \text{ for some } j \ne i,\ d < D_i
   \rbrace$. Suppose that $\sum_i u_i$ is upper semicontinuous on $B$ and that every $u_i$ is
   weakly lower semicontinuous in the own strategy: for every $\bar x \in [a_i, b_i]$ there is
   $\lambda \in [0, 1]$, with $\lambda = 0$ if $\bar x = a_i$ and $\lambda = 1$ if
   $\bar x = b_i$, such that
   $u_i(\bar x, s_{-i}) \le \lambda \liminf_{y \uparrow \bar x} u_i(y, s_{-i}) + (1 - \lambda)
   \liminf_{y \downarrow \bar x} u_i(y, s_{-i})$ for every $s \in B$ at which $u_i$,
   restricted to $B$, is discontinuous at $(\bar x, s_{-i})$. Then there are Borel probability
   measures $\sigma_i$ on $[a_i, b_i]$ forming a mixed Nash equilibrium of the game on $B$ with
   payoffs $u_i$: every $\sigma_i$ is regular, a regular Borel probability measure on $B$ agrees
   with $\prod_j \sigma_j$ on measurable rectangles, and no player $i$ gains by replacing
   $\sigma_i$ with a regular Borel probability measure on $[a_i, b_i]$, expected payoffs being
   integrals against such a regular product measure.

Sources: Partha Dasgupta and Eric Maskin, *The Existence of Equilibrium in Discontinuous
Economic Games, I: Theory*, *The Review of Economic Studies* 53(1):1–26, 1986,
https://doi.org/10.2307/2297588, Theorem 1 (clause 1) and Theorem 5 (clause 2, with weak lower
semicontinuity required on the discontinuity set, which is the form used here) (not read;
unverified). Philip J. Reny, *Nash Equilibrium in Discontinuous Games*, *Annual Review of
Economics* 12:439–470, 2020, https://doi.org/10.1146/annurev-economics-082019-111720,
Section 5, pp. 455–456 (exposition of clause 2) (not read; unverified). -/
public theorem_wanted dasgupta_maskin_discontinuous_game_equilibrium_existence
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ (m : ι → ℕ) (K : ∀ i, Set (EuclideanSpace ℝ (Fin (m i))))
      (u : ι → (∀ i, EuclideanSpace ℝ (Fin (m i))) → ℝ),
      (∀ i, (K i).Nonempty ∧ IsCompact (K i) ∧ Convex ℝ (K i)) →
      (∀ i, UpperSemicontinuousOn (u i) (Set.univ.pi K)) → IsQuasiconcaveInOwn K u →
      IsGraphContinuous K u → ∃ s, IsPureNashOn K u s) ∧
    (∀ (a b : ι → ℝ) (D : ι → ℕ) (f : ι → ι → ℕ → ℝ → ℝ) (u : ι → (ι → ℝ) → ℝ),
      (∀ i, a i < b i) → (∀ i, ∃ M, ∀ s ∈ intervalBox a b, |u i s| ≤ M) →
      (∀ i, Measurable (u i)) →
      (∀ i j, j ≠ i → ∀ d < D i, Continuous (f i j d) ∧ Function.Injective (f i j d)) →
      (∀ i, ∀ s ∈ intervalBox a b, (¬ ∃ j, j ≠ i ∧ ∃ d < D i, s j = f i j d (s i)) →
        ContinuousWithinAt (u i) (intervalBox a b) s) →
      UpperSemicontinuousOn (fun s => ∑ i, u i s) (intervalBox a b) →
      (∀ i, ∀ x ∈ Set.Icc (a i) (b i), ∃ l ∈ Set.Icc (0 : ℝ) 1,
        (x = a i → l = 0) ∧ (x = b i → l = 1) ∧ ∀ s ∈ intervalBox a b,
          ¬ ContinuousWithinAt (u i) (intervalBox a b) (Function.update s i x) →
          u i (Function.update s i x) ≤
            l * Filter.liminf (fun y => u i (Function.update s i y))
                (nhdsWithin x (Set.Iio x)) +
              (1 - l) * Filter.liminf (fun y => u i (Function.update s i y))
                (nhdsWithin x (Set.Ioi x))) →
      ∃ σ : ∀ i, ProbabilityMeasure (Set.Icc (a i) (b i)),
        IsMixedNash (S := fun i => Set.Icc (a i) (b i)) (fun i s => u i fun j => (s j : ℝ)) σ)

-- Player `i` can secure `α` at `s`: one own strategy guarantees at least `α` against all
-- feasible profiles near `s`.
private def CanSecure {ι : Type*} [DecidableEq ι] {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
    (K : ∀ i, Set (E i)) (u : ι → (∀ i, E i) → ℝ) (i : ι) (α : ℝ) (s : ∀ i, E i) : Prop :=
  ∃ x ∈ K i, Filter.Eventually (fun t => α ≤ u i (Function.update t i x))
    (nhdsWithin s (Set.univ.pi K))

-- The closure of the payoff graph over feasible profiles, restricted to feasible profiles.
private def payoffGraphClosure {ι : Type*} {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
    (K : ∀ i, Set (E i)) (u : ι → (∀ i, E i) → ℝ) : Set ((∀ i, E i) × (ι → ℝ)) :=
  closure {p | p.1 ∈ Set.univ.pi K ∧ p.2 = fun i => u i p.1} ∩ {p | p.1 ∈ Set.univ.pi K}

-- Better-reply security.
private def IsBetterReplySecure {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] (K : ∀ i, Set (E i)) (u : ι → (∀ i, E i) → ℝ) : Prop :=
  ∀ s v, (s, v) ∈ payoffGraphClosure K u → ¬ IsPureNashOn K u s →
    ∃ i α, v i < α ∧ CanSecure K u i α s

-- Payoff security.
private def IsPayoffSecure {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] (K : ∀ i, Set (E i)) (u : ι → (∀ i, E i) → ℝ) : Prop :=
  ∀ s ∈ Set.univ.pi K, ∀ ε > 0, ∀ i, CanSecure K u i (u i s - ε) s

-- Reciprocal upper semicontinuity.
private def IsReciprocallyUSC {ι : Type*} {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
    (K : ∀ i, Set (E i)) (u : ι → (∀ i, E i) → ℝ) : Prop :=
  ∀ s v, (s, v) ∈ payoffGraphClosure K u → (∀ i, u i s ≤ v i) → ∀ i, u i s = v i

/-- **Reny's theorem.** Reny (1999, Section 3, Theorem 3.1 and Proposition 3.2, and Section 5,
Corollary 5.2; not read; unverified) states that a better-reply secure game with nonempty compact
convex strategy sets in topological vector spaces and bounded payoffs quasiconcave in the own
strategy has a pure Nash equilibrium, that payoff security and reciprocal upper semicontinuity
together imply better-reply security, and that a game with compact Hausdorff strategy spaces and
bounded measurable payoffs whose mixed extension is better-reply secure has a mixed Nash
equilibrium. Reny (2020, Section 3.1.1, p. 445, Section 3, Theorem 3, p. 444, and Section 5,
Theorem 7, p. 456; not read; unverified) states the definition of better-reply security and the pure
and mixed existence results again.

The statement to prove here: let $N$ be a finite set of players, let every $E_i$ be a Hausdorff real
topological vector space, and let every $S_i$ be a nonempty compact Hausdorff space with its Borel
$\sigma$-algebra. For a profile $s$ and a strategy $x$ of player $i$ write $(x, s_{-i})$ for the
profile that replaces the $i$-th coordinate of $s$ by $x$. Fix strategy sets $K_i \subseteq E_i$,
put $K = \prod_j K_j$, and let $u_i \colon \prod_j E_j \to \mathbb{R}$ be payoffs,
$u = (u_i)_{i \in N}$.

- A profile $s \in K$ is a pure Nash equilibrium if $u_i(x, s_{-i}) \le u_i(s)$ for every player
  $i$ and every $x \in K_i$.
- Player $i$ can secure $\alpha \in \mathbb{R}$ at a profile $s$ if some $x \in K_i$ satisfies
  $u_i(x, t_{-i}) \ge \alpha$ for every $t \in K$ in some neighborhood of $s$.
- $\overline{\Gamma}$ is the set of pairs $(s, v)$ with $s \in K$ that lie in the closure, in
  $\prod_j E_j \times \mathbb{R}^N$, of the graph $\lbrace (t, u(t)) : t \in K \rbrace$.
- The game is better-reply secure if for every $(s, v) \in \overline{\Gamma}$ such that $s$ is
  not a pure Nash equilibrium some player $i$ can secure some $\alpha > v_i$ at $s$; payoff
  secure if for every $s \in K$, every $\varepsilon > 0$ and every player $i$, player $i$ can
  secure $u_i(s) - \varepsilon$ at $s$; and reciprocally upper semicontinuous if every
  $(s, v) \in \overline{\Gamma}$ with $u_i(s) \le v_i$ for every $i$ has $u(s) = v$.

1. (Pure strategies.) If every $K_i$ is nonempty, compact and convex, every $u_i$ is bounded on
   $K$ and quasiconcave in the own strategy (for every $s \in K$ and $\alpha \in \mathbb{R}$ the
   set $\lbrace x \in K_i : u_i(x, s_{-i}) \ge \alpha \rbrace$ is convex), and the game is
   better-reply secure, then it has a pure Nash equilibrium.
2. (A sufficient condition.) For arbitrary strategy sets and payoffs, payoff security and
   reciprocal upper semicontinuity imply better-reply security.
3. (Mixed strategies.) Let $u_i \colon \prod_j S_j \to \mathbb{R}$ be bounded and measurable for
   the Borel $\sigma$-algebra of the product topology. Consider the mixed extension: player $i$
   chooses a regular Borel probability measure $\sigma_i$ on $S_i$, the space of Borel
   probability measures carries the topology of weak convergence, and the payoff
   $U_i(\sigma) = \int u_i \, d\mu$ integrates against a regular Borel probability measure $\mu$
   on $\prod_j S_j$ with $\mu(\prod_j B_j) = \prod_j \sigma_j(B_j)$ for all Borel sets $B_j$ (a
   fixed choice; $U_i(\sigma) = 0$ when none exists, a convention of this formalization). If the
   mixed extension is better-reply secure, then there is a mixed Nash equilibrium: regular Borel
   probability measures $\sigma_i$ for which such a $\mu$ exists and that satisfy
   $U_i(\tau, \sigma_{-i}) \le U_i(\sigma)$ for every player $i$ and every regular Borel
   probability measure $\tau$ on $S_i$.

Sources: Philip J. Reny, *On the Existence of Pure and Mixed Strategy Nash Equilibria in
Discontinuous Games*, *Econometrica* 67(5):1029–1056, 1999,
https://doi.org/10.1111/1468-0262.00069, Section 3, Theorem 3.1 (clause 1) and
Proposition 3.2 (clause 2), and Section 5, Corollary 5.2 (clause 3) (not read; unverified).
Philip J. Reny, *Nash Equilibrium in Discontinuous Games*, *Annual Review of Economics*
12:439–470, 2020, https://doi.org/10.1146/annurev-economics-082019-111720, Section 3.1.1,
p. 445 (definition of better-reply security), Section 3, Theorem 3, p. 444 (clause 1), and
Section 5, Theorem 7, p. 456 (clause 3) (not read; unverified). -/
public theorem_wanted reny_better_reply_secure_equilibrium_existence
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → Type*) [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)]
    [∀ i, ContinuousSMul ℝ (E i)] [∀ i, T2Space (E i)]
    (S : ι → Type*) [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]
    [∀ i, T2Space (S i)] [∀ i, Nonempty (S i)] [∀ i, MeasurableSpace (S i)]
    [∀ i, BorelSpace (S i)] :
    (∀ (K : ∀ i, Set (E i)) (u : ι → (∀ i, E i) → ℝ),
      (∀ i, (K i).Nonempty ∧ IsCompact (K i) ∧ Convex ℝ (K i)) →
      (∀ i, ∃ M, ∀ s ∈ Set.univ.pi K, |u i s| ≤ M) → IsQuasiconcaveInOwn K u →
      IsBetterReplySecure K u → ∃ s, IsPureNashOn K u s) ∧
    (∀ (K : ∀ i, Set (E i)) (u : ι → (∀ i, E i) → ℝ),
      IsPayoffSecure K u → IsReciprocallyUSC K u → IsBetterReplySecure K u) ∧
    (∀ u : ι → (∀ i, S i) → ℝ, (∀ i, ∃ M, ∀ s, |u i s| ≤ M) →
      (∀ i, Measurable (fun s : BorelProfile S => u i s)) →
      IsBetterReplySecure (E := fun i => ProbabilityMeasure (S i))
        (fun i => {τ | (τ : Measure (S i)).Regular})
        (fun i σ => mixedPayoff u (fun j => (σ j : Measure (S j))) i) →
      ∃ σ : ∀ i, ProbabilityMeasure (S i), IsMixedNash u σ)

-- Order upper semicontinuity on a complete lattice, along chains upward and downward.
private def IsOrderUSC {L : Type*} [CompleteLattice L] (f : L → ℝ) : Prop :=
  ∀ C : Set L, IsChain (· ≤ ·) C → C.Nonempty → ∀ ε > 0,
    (∃ c ∈ C, ∀ x ∈ C, c ≤ x → f x ≤ f (sSup C) + ε) ∧
    (∃ c ∈ C, ∀ x ∈ C, x ≤ c → f x ≤ f (sInf C) + ε)

-- Order continuity: both `f` and `-f` are order upper semicontinuous.
private def IsOrderContinuous {L : Type*} [CompleteLattice L] (f : L → ℝ) : Prop :=
  IsOrderUSC f ∧ IsOrderUSC fun x => -f x

-- Supermodular game.
private def IsSupermodularGame {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ i, CompleteLattice (S i)] (u : ι → (∀ i, S i) → ℝ) : Prop :=
  ∀ i, BddAbove (Set.range (u i)) ∧
    (∀ s : ∀ j, S j, IsOrderUSC fun x => u i (Function.update s i x)) ∧
    (∀ x : S i, IsOrderContinuous fun t : (∀ j, S j) => u i (Function.update t i x)) ∧
    (∀ s : ∀ j, S j, ∀ x y : S i,
      u i (Function.update s i x) + u i (Function.update s i y) ≤
        u i (Function.update s i (x ⊔ y)) + u i (Function.update s i (x ⊓ y))) ∧
    (∀ s t : ∀ j, S j, (∀ j, j ≠ i → s j ≤ t j) → ∀ x x' : S i, x ≤ x' →
      u i (Function.update s i x') - u i (Function.update s i x) ≤
        u i (Function.update t i x') - u i (Function.update t i x))

-- `x` is strictly dominated relative to the product set of the `T j`.
private def IsStrictlyDominatedRel {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    (u : ι → (∀ i, S i) → ℝ) (T : ∀ i, Set (S i)) (i : ι) (x : S i) : Prop :=
  ∃ x' : S i, ∀ t : ∀ j, S j, (∀ j, j ≠ i → t j ∈ T j) →
    u i (Function.update t i x) < u i (Function.update t i x')

-- The stages of iterated elimination of strictly dominated strategies.
private def iteratedUndominated {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    (u : ι → (∀ i, S i) → ℝ) : ℕ → ∀ i, Set (S i)
  | 0 => fun _ => Set.univ
  | k + 1 => fun i => {x | x ∈ iteratedUndominated u k i ∧
      ¬ IsStrictlyDominatedRel u (iteratedUndominated u k) i x}

-- The serially undominated profiles.
private def serialUndominated {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    (u : ι → (∀ i, S i) → ℝ) : Set (∀ i, S i) :=
  {s | ∀ k i, s i ∈ iteratedUndominated u k i}

-- A finitely supported correlated equilibrium.
private def IsCorrelatedEquilibriumFin {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    (u : ι → (∀ i, S i) → ℝ) (F : Finset (∀ i, S i)) (w : (∀ i, S i) → ℝ) : Prop :=
  (∀ s ∈ F, 0 < w s) ∧ ∑ s ∈ F, w s = 1 ∧ ∀ i (δ : S i → S i),
    ∑ s ∈ F, w s * u i (Function.update s i (δ (s i))) ≤ ∑ s ∈ F, w s * u i s

-- A finitely supported mixed equilibrium.
private def IsMixedNashFin {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    (u : ι → (∀ i, S i) → ℝ) (F : ∀ i, Finset (S i)) (p : ∀ i, S i → ℝ) : Prop :=
  (∀ j, ∀ x ∈ F j, 0 < p j x) ∧ (∀ j, ∑ x ∈ F j, p j x = 1) ∧ ∀ i (x : S i),
    ∑ s ∈ Fintype.piFinset F, (∏ j, p j (s j)) * u i (Function.update s i x) ≤
      ∑ s ∈ Fintype.piFinset F, (∏ j, p j (s j)) * u i s

-- Adaptive dynamics.
private def IsAdaptive {ι : Type*} [DecidableEq ι] {S : ι → Type*} [∀ i, CompleteLattice (S i)]
    (u : ι → (∀ i, S i) → ℝ) (x : ℕ → ∀ i, S i) : Prop :=
  ∀ T : ℕ, ∃ T' : ℕ, ∀ t ≥ T', ∀ i, ¬ IsStrictlyDominatedRel u
    (fun j => Set.Icc (sInf ((fun τ => x τ j) '' Set.Ico T t))
      (sSup ((fun τ => x τ j) '' Set.Ico T t))) i (x t i)

-- A best-response set.
private def IsBestResponseSet {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ i, MeasurableSpace (S i)] (u : ι → (∀ i, S i) → ℝ) (R : ∀ i, Set (S i)) : Prop :=
  ∀ i, ∀ x ∈ R i, ∃ ν : ProbabilityMeasure (∀ j, S j),
    (ν : Measure (∀ j, S j)) {s | ∀ j, j ≠ i → s j ∈ R j} = 1 ∧
    Integrable (fun s => u i (Function.update s i x)) (ν : Measure (∀ j, S j)) ∧
    ∀ y : S i, Integrable (fun s => u i (Function.update s i y)) (ν : Measure (∀ j, S j)) →
      integral (ν : Measure (∀ j, S j)) (fun s => u i (Function.update s i y)) ≤
        integral (ν : Measure (∀ j, S j)) (fun s => u i (Function.update s i x))

-- Rationalizable profiles.
private def IsRationalizable {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ i, MeasurableSpace (S i)] (u : ι → (∀ i, S i) → ℝ) (s : ∀ i, S i) : Prop :=
  ∃ R, IsBestResponseSet u R ∧ ∀ i, s i ∈ R i

-- A measure-valued correlated equilibrium.
private def IsCorrelatedEquilibriumMeas {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ i, MeasurableSpace (S i)] (u : ι → (∀ i, S i) → ℝ) (μ : Measure (∀ i, S i)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ i, Integrable (u i) μ) ∧ ∀ i (δ : S i → S i), Measurable δ →
    Integrable (fun s => u i (Function.update s i (δ (s i)))) μ →
      integral μ (fun s => u i (Function.update s i (δ (s i)))) ≤ integral μ (fun s => u i s)

-- A measure-valued mixed equilibrium, against the product measure.
private def IsMixedNashMeas {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, MeasurableSpace (S i)] (u : ι → (∀ i, S i) → ℝ)
    (σ : ∀ i, ProbabilityMeasure (S i)) : Prop :=
  (∀ i, Integrable (u i) (Measure.pi fun j => (σ j : Measure (S j)))) ∧
    ∀ i (x : S i), Integrable (fun s => u i (Function.update s i x))
        (Measure.pi fun j => (σ j : Measure (S j))) →
      integral (Measure.pi fun j => (σ j : Measure (S j)))
          (fun s => u i (Function.update s i x)) ≤
        integral (Measure.pi fun j => (σ j : Measure (S j))) (fun s => u i s)

/-- **Milgrom–Roberts theorem.** Milgrom and Roberts (1990, Section 2, pp. 1264–1265, Theorem 5,
p. 1265, and its corollaries, p. 1266, and Section 3, condition (A6) and Theorem 8, p. 1269, and its
first corollary, p. 1270; not read; unverified) state that in a supermodular game the serially
undominated strategies have a largest and a smallest profile, both pure Nash equilibria; that the
profiles between these two contain the rationalizable profiles and the supports of the mixed and
correlated equilibria; that the game has a unique pure Nash equilibrium exactly when the two
coincide, that is, when it is dominance solvable; and that every sequence of profiles that follows
adaptive dynamics has its order limits between these two equilibria.

The statement to prove here: let $N$ be a finite set of players, let every strategy set $S_i$ be a
complete lattice, give $S = \prod_j S_j$ the coordinatewise order, and let
$u_i \colon S \to \mathbb{R}$ be payoffs. For a profile $s$ and $x \in S_i$ write $(x, s_{-i})$ for
the profile that replaces the $i$-th coordinate of $s$ by $x$.

A real function $f$ on a complete lattice is order upper semicontinuous if for every nonempty
chain $C$ and every $\varepsilon > 0$ there is $c \in C$ with $f(x) \le f(\sup C) + \varepsilon$
for all $x \in C$ with $x \ge c$, and there is $c' \in C$ with $f(x) \le f(\inf C) + \varepsilon$
for all $x \in C$ with $x \le c'$; it is order continuous if $f$ and $-f$ are both order upper
semicontinuous. The game is supermodular if for every player $i$: $u_i$ is bounded above;
$x \mapsto u_i(x, s_{-i})$ is order upper semicontinuous on $S_i$ for every $s$;
$t \mapsto u_i(x, t_{-i})$ is order continuous on $S$ for every $x \in S_i$;
$u_i(x, s_{-i}) + u_i(y, s_{-i}) \le u_i(x \vee y, s_{-i}) + u_i(x \wedge y, s_{-i})$ for all
$s$ and $x, y \in S_i$; and $u_i$ has increasing differences: if $s_j \le t_j$ for every
$j \ne i$ and $x \le x'$ in $S_i$, then
$u_i(x', s_{-i}) - u_i(x, s_{-i}) \le u_i(x', t_{-i}) - u_i(x, t_{-i})$.

A strategy $x \in S_i$ is strictly dominated relative to sets $T_j \subseteq S_j$ if some
$x' \in S_i$ satisfies $u_i(x, t_{-i}) < u_i(x', t_{-i})$ for every profile $t$ with $t_j \in T_j$
for all $j \ne i$. Let $T^0_i = S_i$, let $T^{k+1}_i$ be the set of $x \in T^k_i$ that are not
strictly dominated relative to $(T^k_j)_j$, and let $T^{\infty}$ be the set of profiles $s$ with
$s_i \in T^k_i$ for all $i$ and $k$. A pure Nash equilibrium is a profile $s$ with
$u_i(x, s_{-i}) \le u_i(s)$ for all $i$ and $x \in S_i$.

If the game is supermodular, then there are profiles $\underline{s}$ and $\bar s$ such that:

1. $\bar s$ is the largest and $\underline{s}$ the smallest element of $T^{\infty}$, and both
   are pure Nash equilibria; every pure Nash equilibrium lies in $T^{\infty}$.
2. (Finitely supported equilibria.) If finite sets $F_j \subseteq S_j$ and weights $p_j > 0$ on
   $F_j$ with $\sum_{x \in F_j} p_j(x) = 1$ form a mixed equilibrium, that is
   $\sum_{s \in \prod_j F_j} \prod_j p_j(s_j) \, u_i(x, s_{-i}) \le
   \sum_{s \in \prod_j F_j} \prod_j p_j(s_j) \, u_i(s)$ for every $i$ and $x \in S_i$, then
   $\underline{s}_j \le x \le \bar s_j$ for every $x \in F_j$. If a finite set $F \subseteq S$
   and weights $w > 0$ on $F$ with $\sum_{s \in F} w(s) = 1$ form a correlated equilibrium, that
   is $\sum_{s \in F} w(s) \, u_i(\delta(s_i), s_{-i}) \le \sum_{s \in F} w(s) \, u_i(s)$ for
   every $i$ and every map $\delta \colon S_i \to S_i$, then $\underline{s} \le s \le \bar s$
   for every $s \in F$.
3. (Measure-valued equilibria.) Equip every $S_i$ with a $\sigma$-algebra in which singletons
   are measurable and the maps $x \mapsto x \vee c$ and $x \mapsto x \wedge c$ are measurable for
   every $c \in S_i$, give $S$ the product $\sigma$-algebra, and suppose every $u_i$ is
   measurable. Measures of sets that need not be measurable are outer measures. Then:
   - every rationalizable profile $s$ satisfies $\underline{s} \le s \le \bar s$, where $s$ is
     rationalizable if there are sets $R_j \subseteq S_j$ with $s_j \in R_j$ for all $j$ such
     that for every $i$ and $x \in R_i$ some probability measure $\nu$ on $S$ gives measure one
     to $\lbrace t : t_j \in R_j \text{ for all } j \ne i \rbrace$, makes
     $t \mapsto u_i(x, t_{-i})$ integrable, and satisfies
     $\int u_i(y, t_{-i}) \, d\nu(t) \le \int u_i(x, t_{-i}) \, d\nu(t)$ for every $y \in S_i$
     for which the left integrand is integrable;
   - every correlated equilibrium $\mu$ satisfies
     $\mu(\lbrace s : \underline{s} \le s \le \bar s \rbrace) = 1$, where a correlated
     equilibrium is a probability measure on $S$ under which every $u_i$ is integrable and
     $\int u_i(\delta(s_i), s_{-i}) \, d\mu(s) \le \int u_i \, d\mu$ for every $i$ and every
     measurable $\delta \colon S_i \to S_i$ for which the left integrand is integrable;
   - every mixed Nash equilibrium $(\sigma_i)_i$ satisfies
     $\sigma_i([\underline{s}_i, \bar s_i]) = 1$ for every $i$, where a mixed Nash equilibrium is
     a family of probability measures $\sigma_i$ on $S_i$ whose product measure $\mu$ makes every
     $u_i$ integrable and satisfies $\int u_i(x, s_{-i}) \, d\mu(s) \le \int u_i \, d\mu$ for
     every $i$ and every $x \in S_i$ for which the left integrand is integrable.
4. (Dominance solvability.) The game has exactly one pure Nash equilibrium if and only if
   $\underline{s} = \bar s$, and $\underline{s} = \bar s$ if and only if $T^{\infty}$ is a single
   profile.
5. (Learning.) Let $(x(t))_{t \in \mathbb{N}}$ be a sequence of profiles that follows adaptive
   dynamics: for every $T$ there is $T'$ such that for every $t \ge T'$ and every player $i$ the
   strategy $x_i(t)$ is not strictly dominated relative to the order intervals
   $[\inf P_j, \sup P_j]$, where $P_j = \lbrace x_j(\tau) : T \le \tau < t \rbrace$. Then
   $\underline{s} \le \liminf_t x(t) \le \limsup_t x(t) \le \bar s$, with the order limits
   $\liminf_t x(t) = \sup_T \inf_{t \ge T} x(t)$ and $\limsup_t x(t) = \inf_T \sup_{t \ge T} x(t)$
   in the complete lattice $S$.

Sources: Paul Milgrom and John Roberts, *Rationalizability, Learning, and Equilibrium in Games
with Strategic Complementarities*, *Econometrica* 58(6):1255–1277, 1990,
https://doi.org/10.2307/2938316, Section 2, Theorem 5, p. 1265, and its corollaries, p. 1266
(clauses 1 and 4); Section 2, pp. 1264–1265 (clauses 2 and 3: serially undominated strategies
contain the rationalizable strategies and the supports of mixed and correlated equilibria);
Section 3, condition (A6), p. 1269, Theorem 8, p. 1269, and its first corollary, p. 1270
(clause 5) (not read; unverified). The measurability hypotheses of clause 3 (measurable
singletons, measurable lattice operations and measurable payoffs, in place of a compact
metrizable topology with closed order intervals) are this formalization's own formulation. -/
public theorem_wanted milgrom_roberts_supermodular_games
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, CompleteLattice (S i)]
    (u : ι → (∀ i, S i) → ℝ) :
    IsSupermodularGame u → ∃ hi lo : ∀ i, S i,
      IsGreatest (serialUndominated u) hi ∧ IsLeast (serialUndominated u) lo ∧
      IsPureNashOn (fun _ => Set.univ) u hi ∧ IsPureNashOn (fun _ => Set.univ) u lo ∧
      (∀ s, IsPureNashOn (fun _ => Set.univ) u s → s ∈ serialUndominated u) ∧
      (∀ (F : ∀ j, Finset (S j)) (p : ∀ j, S j → ℝ), IsMixedNashFin u F p →
        ∀ j, ∀ x ∈ F j, lo j ≤ x ∧ x ≤ hi j) ∧
      (∀ (F : Finset (∀ j, S j)) (w : (∀ j, S j) → ℝ), IsCorrelatedEquilibriumFin u F w →
        ∀ s ∈ F, lo ≤ s ∧ s ≤ hi) ∧
      (∀ (_ : ∀ i, MeasurableSpace (S i)), (∀ i, MeasurableSingletonClass (S i)) →
        (∀ i (c : S i), Measurable (fun x => x ⊔ c) ∧ Measurable (fun x => x ⊓ c)) →
        (∀ i, Measurable (u i)) →
        (∀ s, IsRationalizable u s → lo ≤ s ∧ s ≤ hi) ∧
        (∀ μ, IsCorrelatedEquilibriumMeas u μ → μ {s | lo ≤ s ∧ s ≤ hi} = 1) ∧
        ∀ σ, IsMixedNashMeas u σ → ∀ i, (σ i : Measure (S i)) (Set.Icc (lo i) (hi i)) = 1) ∧
      ((∃! s, IsPureNashOn (fun _ => Set.univ) u s) ↔ lo = hi) ∧
      (lo = hi ↔ ∃ s, serialUndominated u = {s}) ∧
      ∀ x : ℕ → ∀ i, S i, IsAdaptive u x →
        lo ≤ Filter.liminf x Filter.atTop ∧
          Filter.liminf x Filter.atTop ≤ Filter.limsup x Filter.atTop ∧
          Filter.limsup x Filter.atTop ≤ hi

-- The derivative of `f` in the own strategy `x i`, as a continuous linear functional.
private noncomputable def ownFDeriv {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (f : (∀ i, E i) → ℝ) (i : ι) (x : ∀ i, E i) : E i →L[ℝ] ℝ :=
  fderiv ℝ (fun y => f (Function.update x i y)) (x i)

-- Rosen's equilibrium point for the coupled constraint set `R`.
private def IsRosenEquilibrium {ι : Type*} [DecidableEq ι] {E : ι → Type*} (R : Set (∀ i, E i))
    (φ : ι → (∀ i, E i) → ℝ) (x : ∀ i, E i) : Prop :=
  x ∈ R ∧ ∀ i (y : E i), Function.update x i y ∈ R → φ i (Function.update x i y) ≤ φ i x

-- Rosen's normalized equilibrium point for the weights `r`.
private def IsNormalizedEquilibrium {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] {k : ℕ}
    (R : Set (∀ i, E i)) (φ : ι → (∀ i, E i) → ℝ) (h : Fin k → (∀ i, E i) → ℝ)
    (r : ι → ℝ) (x : ∀ i, E i) : Prop :=
  IsRosenEquilibrium R φ x ∧ ∃ w : Fin k → ℝ, (∀ j, 0 ≤ w j) ∧ (∀ j, w j * h j x = 0) ∧
    ∀ i, r i • ownFDeriv (φ i) i x + ∑ j, w j • ownFDeriv (h j) i x = 0

-- Diagonal strict concavity for the weights `r`.
private def IsDiagonallyStrictlyConcave {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] (R : Set (∀ i, E i))
    (φ : ι → (∀ i, E i) → ℝ) (r : ι → ℝ) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, x ≠ y → 0 < ∑ i, r i * ownFDeriv (φ i) i x (y i - x i) +
    ∑ i, r i * ownFDeriv (φ i) i y (x i - y i)

/-- **Rosen's theorem.** Rosen (1965, Theorems 1, 2, 3, 4 and 6; not read; unverified) states that a
concave game on a compact convex set of profiles has an equilibrium point; that, for constraints
given by concave functions, there is a normalized equilibrium point for every positive weight
vector; that diagonal strict concavity of the weighted sum of payoffs gives at most one normalized
equilibrium point for those weights; that, when every constraint involves the strategy of a single
player, every equilibrium point is normalized and diagonal strict concavity gives exactly one
equilibrium point; and that negative definiteness of the symmetrized Jacobian of the pseudogradient
implies diagonal strict concavity. Ozdaglar (2010, Section 3, Definition 4 and Theorem 4,
pp. 6-10–6-11; not read; unverified) states this sufficient condition and the uniqueness result in
lecture notes.

The statement to prove here: let $N$ be a finite set of players, let player $i$ choose
$x_i \in \mathbb{R}^{m_i}$, and write profiles as $x = (x_j)_j \in \prod_j \mathbb{R}^{m_j}$ and
$(y, x_{-i})$ for the profile that replaces $x_i$ by $y$. Let $R$ be a nonempty compact convex set
of profiles, let $U$ be an open convex set of profiles containing $\prod_j \operatorname{pr}_j(R)$,
where $\operatorname{pr}_j(R) \subseteq \mathbb{R}^{m_j}$ is the projection of $R$ onto the
coordinates of player $j$, and let every payoff $\varphi_i$ be continuous on $U$ and such that, for
every $x \in U$, the map $y \mapsto \varphi_i(y, x_{-i})$ is concave on
$\lbrace y : (y, x_{-i}) \in U \rbrace$.

An equilibrium point is a profile $x \in R$ with $\varphi_i(y, x_{-i}) \le \varphi_i(x)$ for
every player $i$ and every $y$ with $(y, x_{-i}) \in R$. For a function $f$ of profiles,
$\nabla_i f(x)$ is the derivative at $x_i$ of $y \mapsto f(y, x_{-i})$, a linear functional on
$\mathbb{R}^{m_i}$. For weights $r = (r_i)_i$ with every $r_i > 0$, the weighted sum
$\sum_i r_i \varphi_i$ is diagonally strictly concave on $R$ if
$\sum_i r_i \nabla_i \varphi_i(x)(y_i - x_i) + \sum_i r_i \nabla_i \varphi_i(y)(x_i - y_i) > 0$
for all distinct $x, y \in R$.

1. (Existence.) An equilibrium point exists.
2. (A sufficient condition.) Suppose every $\varphi_i$ is twice continuously differentiable on
   $U$ and let all $r_i > 0$. Write $g(z, r) = (r_i \nabla_i \varphi_i(z))_i$ for the
   pseudogradient and $J(x, r)$ for its Jacobian in $z$ at $x$. If $w^{\top} J(x, r) w < 0$ for
   every $x \in R$ and every nonzero $w \in \prod_j \mathbb{R}^{m_j}$, that is, if
   $J(x, r) + J(x, r)^{\top}$ is negative definite on $R$, then $\sum_i r_i \varphi_i$ is
   diagonally strictly concave on $R$.

Suppose further that $R = \lbrace x : h_j(x) \ge 0 \text{ for } j = 1, \dots, k \rbrace$ for
concave continuously differentiable functions $h_1, \dots, h_k$ on all profiles, that some
profile $x$ has $h_j(x) > 0$ for every $j$ (Slater's condition), and that for every player $i$
the map $y \mapsto \varphi_i(y, x_{-i})$ is differentiable at $x_i$ for every $x \in U$ and
$x \mapsto \nabla_i \varphi_i(x)$ is continuous on $U$. An equilibrium point $x$ is normalized
for $r$ if there are multipliers $w_1, \dots, w_k \ge 0$ with $w_j h_j(x) = 0$ for every $j$
and $r_i \nabla_i \varphi_i(x) + \sum_j w_j \nabla_i h_j(x) = 0$ for every player $i$.

3. (Normalized equilibria.) For every $r$ with all $r_i > 0$ there is a normalized equilibrium
   point for $r$.
4. (Uniqueness.) For every $r$ with all $r_i > 0$ such that $\sum_i r_i \varphi_i$ is
   diagonally strictly concave on $R$, there is at most one normalized equilibrium point for
   $r$.
5. (Uncoupled constraints.) If every constraint $h_j$ depends only on the strategy of a single
   player, then every equilibrium point is a normalized equilibrium point for every $r$ with all
   $r_i > 0$, and diagonal strict concavity for some such $r$ implies that there is exactly one
   equilibrium point.

Sources: J. B. Rosen, *Existence and Uniqueness of Equilibrium Points for Concave $N$-Person
Games*, *Econometrica* 33(3):520–534, 1965, https://doi.org/10.2307/1911749, Theorem 1
(clause 1), Theorem 2 (clause 3), Theorem 3 (clause 4), Theorem 4 (clause 5) and Theorem 6
(clause 2) (not read; unverified). Asu Ozdaglar, *MIT 6.254 Game Theory with Engineering
Applications, Lecture 6: Continuous and Discontinuous Games*, Spring 2010, Section 3,
Definition 4 and Theorem 4, pp. 6-10–6-11 (clauses 2 and 4) (not read; unverified). -/
public theorem_wanted rosen_concave_game_existence_uniqueness
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
    (R U : Set (∀ i, EuclideanSpace ℝ (Fin (m i))))
    (φ : ι → (∀ i, EuclideanSpace ℝ (Fin (m i))) → ℝ) :
    R.Nonempty → IsCompact R → Convex ℝ R → IsOpen U → Convex ℝ U →
    Set.univ.pi (fun j => (fun x : ∀ i, EuclideanSpace ℝ (Fin (m i)) => x j) '' R) ⊆ U →
    (∀ i, ContinuousOn (φ i) U) →
    (∀ i, ∀ x ∈ U, ConcaveOn ℝ {y | Function.update x i y ∈ U}
      (fun y => φ i (Function.update x i y))) →
    (∃ x, IsRosenEquilibrium R φ x) ∧
    ((∀ i, ContDiffOn ℝ 2 (φ i) U) → ∀ r : ι → ℝ, (∀ i, 0 < r i) →
      (∀ x ∈ R, ∀ w : ∀ i, EuclideanSpace ℝ (Fin (m i)), w ≠ 0 →
        fderiv ℝ (fun z => ∑ i, r i * ownFDeriv (φ i) i z (w i)) x w < 0) →
      IsDiagonallyStrictlyConcave R φ r) ∧
    ∀ (k : ℕ) (h : Fin k → (∀ i, EuclideanSpace ℝ (Fin (m i))) → ℝ),
      R = {x | ∀ j, 0 ≤ h j x} → (∀ j, ConcaveOn ℝ Set.univ (h j)) →
      (∀ j, ContDiff ℝ 1 (h j)) → (∃ x, ∀ j, 0 < h j x) →
      (∀ i, ∀ x ∈ U, DifferentiableAt ℝ (fun y => φ i (Function.update x i y)) (x i)) →
      (∀ i, ContinuousOn (fun x => ownFDeriv (φ i) i x) U) →
      (∀ r : ι → ℝ, (∀ i, 0 < r i) → ∃ x, IsNormalizedEquilibrium R φ h r x) ∧
      (∀ r : ι → ℝ, (∀ i, 0 < r i) → IsDiagonallyStrictlyConcave R φ r →
        ∀ x y, IsNormalizedEquilibrium R φ h r x → IsNormalizedEquilibrium R φ h r y →
          x = y) ∧
      ((∃ o : Fin k → ι, ∀ j, ∀ x y : ∀ i, EuclideanSpace ℝ (Fin (m i)),
          x (o j) = y (o j) → h j x = h j y) →
        (∀ x, IsRosenEquilibrium R φ x → ∀ r : ι → ℝ, (∀ i, 0 < r i) →
          IsNormalizedEquilibrium R φ h r x) ∧
        ∀ r : ι → ℝ, (∀ i, 0 < r i) → IsDiagonallyStrictlyConcave R φ r →
          ∃! x, IsRosenEquilibrium R φ x)

end WantedExt.GameTheory.ContinuousDiscontinuousSupermodularGamesWanted
