/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Quasiconvex

/-!
# Monotone comparative statics and quasiconcave programming

Statements of Topkis's monotonicity theorem, the Milgrom–Shannon monotone comparative statics
theorem and the Arrow–Enthoven quasiconcave programming theorem.
-/

set_option autoImplicit false

namespace WantedExt.Economics.MonotoneComparativeStaticsWanted

-- The strong set order between two subsets of a lattice: the meet of a point of the first
-- and a point of the second lies in the first, and their join lies in the second.
private def StrongSetLE {X : Type*} [Lattice X] (S S' : Set X) : Prop :=
  ∀ x ∈ S, ∀ x' ∈ S', x ⊓ x' ∈ S ∧ x ⊔ x' ∈ S'

-- A set-valued map is ascending: a larger parameter gives a larger set in the strong set
-- order.
private def IsAscending {X T : Type*} [Lattice X] [Preorder T] (F : T → Set X) : Prop :=
  ∀ t t' : T, t ≤ t' → StrongSetLE (F t) (F t')

-- Supermodularity on the whole lattice.
private def IsSupermodular {X : Type*} [Lattice X] (g : X → ℝ) : Prop :=
  ∀ x y : X, g x + g y ≤ g (x ⊔ y) + g (x ⊓ y)

-- Increasing differences in the choice and the parameter.
private def HasIncreasingDifferences {X T : Type*} [Preorder X] [Preorder T]
    (f : X → T → ℝ) : Prop :=
  ∀ x x' : X, ∀ t t' : T, x ≤ x' → t ≤ t' → f x' t - f x t ≤ f x' t' - f x t'

-- The set of maximizers of a function over a set.
private def argmaxOn {X : Type*} (g : X → ℝ) (S : Set X) : Set X :=
  {x | x ∈ S ∧ ∀ y ∈ S, g y ≤ g x}

-- Quasisupermodularity: the weak and the strict ordinal forms of supermodularity.
private def IsQuasisupermodular {X : Type*} [Lattice X] (g : X → ℝ) : Prop :=
  ∀ x y : X, (g (x ⊓ y) ≤ g x → g y ≤ g (x ⊔ y)) ∧ (g (x ⊓ y) < g x → g y < g (x ⊔ y))

-- The single crossing property in the choice and the parameter, weak and strict forms.
private def HasSingleCrossing {X T : Type*} [Preorder X] [Preorder T] (f : X → T → ℝ) :
    Prop :=
  ∀ x x' : X, ∀ t t' : T, x ≤ x' → t ≤ t' →
    (f x t ≤ f x' t → f x t' ≤ f x' t') ∧ (f x t < f x' t → f x t' < f x' t')

/-- **Topkis's monotonicity theorem.** Let $X$ be a lattice with join $\vee$ and meet $\wedge$,
and let $T$ be a partially ordered set. For subsets $A, A'$ of $X$ write $A \sqsubseteq A'$
(the strong set order) if $x \wedge x' \in A$ and $x \vee x' \in A'$ for all $x \in A$ and
$x' \in A'$, and call a map $G$ from $T$ to subsets of $X$ ascending if $t \le t'$ implies
$G(t) \sqsubseteq G(t')$. Let $t \mapsto S_t$ be an ascending map from $T$ to subsets of $X$,
and let $f : X \times T \to \mathbb{R}$ be such that, for every $t \in T$, the function
$f(\cdot, t)$ is supermodular on $X$, that is,
$f(x, t) + f(y, t) \le f(x \vee y, t) + f(x \wedge y, t)$ for all $x, y \in X$, and $f$ has
increasing differences, that is,
$f(x', t) - f(x, t) \le f(x', t') - f(x, t')$ for all $x \le x'$ in $X$ and $t \le t'$ in $T$.
Then the map sending $t$ to the set
$\lbrace x \in S_t : f(y, t) \le f(x, t) \text{ for all } y \in S_t \rbrace$ of maximizers of
$f(\cdot, t)$ over $S_t$ is ascending.

Sources: D. M. Topkis, "Minimizing a Submodular Function on a Lattice", *Operations Research*
26(2), 1978, [doi:10.1287/opre.26.2.305](https://doi.org/10.1287/opre.26.2.305), Theorem 6.1
(not read; unverified); P. Milgrom and C. Shannon, "Monotone Comparative Statics",
*Econometrica* 62(1), 1994, [doi:10.2307/2951479](https://doi.org/10.2307/2951479),
Theorem 5 (p. 164) (not read; unverified). -/
public theorem_wanted topkis_monotonicity {X T : Type*} [Lattice X] [PartialOrder T]
    (S : T → Set X) (hS : IsAscending S) (f : X → T → ℝ)
    (hf_super : ∀ t, IsSupermodular (fun x => f x t))
    (hf_diff : HasIncreasingDifferences f) :
    IsAscending (fun t => argmaxOn (fun x => f x t) (S t))

/-- **Milgrom–Shannon monotone comparative statics theorem.** Let $X$ be a lattice with join
$\vee$ and meet $\wedge$, let $T$ be a partially ordered set, and let
$f : X \times T \to \mathbb{R}$. For subsets $A, A'$ of $X$ write $A \sqsubseteq A'$ (the strong
set order) if $x \wedge x' \in A$ and $x \vee x' \in A'$ for all $x \in A$ and $x' \in A'$, and
for $t \in T$ and $S \subseteq X$ let
$M(t, S) = \lbrace x \in S : f(y, t) \le f(x, t) \text{ for all } y \in S \rbrace$ be the set of
maximizers of $f(\cdot, t)$ over $S$. Then the following are equivalent:

1. $M(t, S) \sqsubseteq M(t', S')$ for all $t \le t'$ in $T$ and all subsets $S, S'$ of $X$
   with $S \sqsubseteq S'$;
2. for every $t \in T$ the function $f(\cdot, t)$ is quasisupermodular, that is, for all
   $x, y \in X$, $f(x \wedge y, t) \le f(x, t)$ implies $f(y, t) \le f(x \vee y, t)$ and
   $f(x \wedge y, t) < f(x, t)$ implies $f(y, t) < f(x \vee y, t)$; and $f$ has the single
   crossing property, that is, for all $x \le x'$ in $X$ and $t \le t'$ in $T$,
   $f(x, t) \le f(x', t)$ implies $f(x, t') \le f(x', t')$ and $f(x, t) < f(x', t)$ implies
   $f(x, t') < f(x', t')$.

Source: P. Milgrom and C. Shannon, "Monotone Comparative Statics", *Econometrica* 62(1), 1994,
[doi:10.2307/2951479](https://doi.org/10.2307/2951479), Theorem 4 (p. 162)
(not read; unverified). -/
public theorem_wanted milgrom_shannon_monotone_comparative_statics {X T : Type*} [Lattice X]
    [PartialOrder T] (f : X → T → ℝ) :
    (∀ t t' : T, ∀ S S' : Set X, t ≤ t' → StrongSetLE S S' →
        StrongSetLE (argmaxOn (fun x => f x t) S) (argmaxOn (fun x => f x t') S')) ↔
      ((∀ t, IsQuasisupermodular (fun x => f x t)) ∧ HasSingleCrossing f)

-- The nonnegative orthant: every coordinate is nonnegative.
private def nonnegOrthant (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i}

-- The partial derivative in the j-th coordinate: the Fréchet derivative applied to the j-th
-- standard basis vector (zero where the function is not differentiable).
private noncomputable def partialDeriv {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (j : Fin n) : ℝ :=
  fderiv ℝ f x (Pi.single j 1)

-- The feasible set: nonnegative points at which every constraint function is nonnegative.
private def feasibleSet {n m : ℕ} (g : Fin m → (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ nonnegOrthant n ∧ ∀ k, 0 ≤ g k x}

-- The j-th partial derivative of the Lagrangian: the objective's partial derivative plus
-- the multiplier-weighted partial derivatives of the constraint functions.
private noncomputable def lagrangianPartial {n m : ℕ} (f : (Fin n → ℝ) → ℝ)
    (g : Fin m → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (μ : Fin m → ℝ) (j : Fin n) : ℝ :=
  partialDeriv f x j + ∑ k, μ k * partialDeriv (g k) x j

-- The Karush–Kuhn–Tucker conditions at a point and a multiplier vector.
private def IsKKTPoint {n m : ℕ} (f : (Fin n → ℝ) → ℝ) (g : Fin m → (Fin n → ℝ) → ℝ)
    (x₀ : Fin n → ℝ) (μ : Fin m → ℝ) : Prop :=
  x₀ ∈ nonnegOrthant n ∧ (∀ k, 0 ≤ μ k) ∧
    (∀ j, lagrangianPartial f g x₀ μ j ≤ 0) ∧
    (∀ j, x₀ j * lagrangianPartial f g x₀ μ j = 0) ∧
    (∀ k, 0 ≤ g k x₀) ∧ ∀ k, μ k * g k x₀ = 0

/-- **Arrow–Enthoven quasiconcave programming theorem.** Let $n$ and $m$ be natural numbers,
let $\mathbb{R}^n_{+}$ be the set of vectors in $\mathbb{R}^n$ with all coordinates
nonnegative, and let $f, g_1, \dots, g_m : \mathbb{R}^n \to \mathbb{R}$ be quasiconcave on
$\mathbb{R}^n_{+}$ (their upper level sets within $\mathbb{R}^n_{+}$ are convex). Assume that
there is an open set $U \supseteq \mathbb{R}^n_{+}$ on which $f$ and every $g_k$ are
differentiable. Write $\partial \varphi / \partial x_j \,(x)$ for the derivative of $\varphi$
at $x$ applied to the $j$-th standard basis vector (taken to be $0$ where $\varphi$ is not
differentiable at $x$), let
$\partial L / \partial x_j \,(x, \mu) = \partial f / \partial x_j \,(x)$
$+ \sum_{k} \mu_k\, \partial g_k / \partial x_j \,(x)$,
and let $F = \lbrace x \in \mathbb{R}^n_{+} : g_k(x) \ge 0 \text{ for all } k \rbrace$. Let
$x^0 \in \mathbb{R}^n$ and $\mu \in \mathbb{R}^m$ satisfy the Karush–Kuhn–Tucker conditions:
$x^0 \in \mathbb{R}^n_{+}$; $\mu_k \ge 0$, $g_k(x^0) \ge 0$ and $\mu_k\, g_k(x^0) = 0$ for all
$k$; and $\partial L / \partial x_j \,(x^0, \mu) \le 0$ and
$x^0_j\, \partial L / \partial x_j \,(x^0, \mu) = 0$ for all $j$. Assume moreover that at least
one of the following holds:

1. $\partial f / \partial x_j \,(x^0) < 0$ for some $j$;
2. $\partial f / \partial x_j \,(x^0) > 0$ for some $j$ such that $x_j > 0$ for some $x \in F$;
3. the derivative of $f$ at $x^0$ is nonzero, and on some neighborhood $V$ of $x^0$ the
   function $f$ is differentiable and its derivative is differentiable;
4. $f$ is concave on $\mathbb{R}^n_{+}$.

Then $f(x) \le f(x^0)$ for every $x \in F$.

Source: K. J. Arrow and A. C. Enthoven, "Quasi-Concave Programming", *Econometrica* 29(4),
1961, [doi:10.2307/1911819](https://doi.org/10.2307/1911819), Theorem 1
(not read; unverified). -/
public theorem_wanted arrow_enthoven_quasiconcave_programming {n m : ℕ}
    (f : (Fin n → ℝ) → ℝ) (g : Fin m → (Fin n → ℝ) → ℝ)
    (hf_qc : QuasiconcaveOn ℝ (nonnegOrthant n) f)
    (hg_qc : ∀ k, QuasiconcaveOn ℝ (nonnegOrthant n) (g k))
    (h_diff : ∃ U : Set (Fin n → ℝ), IsOpen U ∧ nonnegOrthant n ⊆ U ∧
      DifferentiableOn ℝ f U ∧ ∀ k, DifferentiableOn ℝ (g k) U)
    (x₀ : Fin n → ℝ) (μ : Fin m → ℝ) (h_kkt : IsKKTPoint f g x₀ μ)
    (h_cond : (∃ j, partialDeriv f x₀ j < 0) ∨
      (∃ j, 0 < partialDeriv f x₀ j ∧ ∃ x ∈ feasibleSet g, 0 < x j) ∨
      (fderiv ℝ f x₀ ≠ 0 ∧ ∃ V ∈ nhds x₀, DifferentiableOn ℝ f V ∧
        DifferentiableOn ℝ (fderiv ℝ f) V) ∨
      ConcaveOn ℝ (nonnegOrthant n) f) :
    ∀ x ∈ feasibleSet g, f x ≤ f x₀

end WantedExt.Economics.MonotoneComparativeStaticsWanted
