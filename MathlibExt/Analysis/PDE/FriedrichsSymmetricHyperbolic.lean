/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Order.Interval.Set.Defs

/-!
# Friedrichs symmetric hyperbolic first-order systems

A first-order linear system is symmetric hyperbolic when every spatial flux matrix is symmetric;
with a non-identity time coefficient `A⁰`, `A⁰` is symmetric too and uniformly positive definite.
The definitions follow K. O. Friedrichs, *Symmetric hyperbolic linear differential equations*
(1954), Section 1 (not read; unverified), and L. C. Evans, *Partial Differential Equations*,
2nd ed., Section 7.3.2 (not read; unverified).

## Main definitions

* `IsSymmetricHyperbolic T A`: every spatial flux matrix `Aʲ(x, t)` with `0 ≤ t ≤ T` is
  symmetric.
* `IsSymmetricHyperbolicWithTimeCoeff T A A₀`: moreover the time coefficient `A⁰(x, t)` is
  symmetric for `0 ≤ t ≤ T`, and one `θ > 0` satisfies `A⁰(x, t) ≥ θI` for all these `(x, t)`.
* `symmetricHyperbolic`: the pair of these two conditions, with their characterizations, for
  `n ≥ 1` spatial variables, `m ≥ 1` unknowns and `T > 0`.

## Implementation notes

The construction of `symmetricHyperbolic` does not use its hypotheses `0 < n`, `0 < m` and
`0 < T`; the two predicates state the same conditions for every `n`, `m` and `T`.

In `IsSymmetricHyperbolicWithTimeCoeff`, the symmetry of `A⁰` follows from the positive
semidefiniteness of `A⁰ - θ • 1`, which includes symmetry; it is stated anyway, as in the
characterization in `symmetricHyperbolic`, which then holds by `Iff.rfl`.
-/

@[expose] public section

-- The namespace keeps the full name under which the page of the moved declaration
-- `symmetricHyperbolic` is linked.
namespace MathlibExt.Analysis.PDE.FriedrichsSymmetricHyperbolicWanted

/-- **Symmetric hyperbolic first-order linear system.** Let $n$ and $m$ be natural numbers and
$T$ a real number, and for $j = 1, \dots, n$, $x \in \mathbb{R}^n$ and $t \in \mathbb{R}$ let
$A^j(x, t)$ be a real $m \times m$ matrix. The system
$\partial_t u + \sum_{j=1}^n A^j(x, t) \, \partial_{x_j} u + B(x, t) \, u = f(x, t)$ for an
unknown $u : \mathbb{R}^n \times [0, T] \to \mathbb{R}^m$, with any lower-order coefficients
$B(x, t) \in \mathbb{R}^{m \times m}$ and source terms $f(x, t) \in \mathbb{R}^m$, is symmetric
hyperbolic when $A^j(x, t)^{\mathsf{T}} = A^j(x, t)$ for every $j$, every $x \in \mathbb{R}^n$
and every $t \in [0, T]$, the set of $t$ with $0 \le t \le T$, which is empty when $T < 0$.

Sources: K. O. Friedrichs, *Symmetric hyperbolic linear differential equations*,
_Comm. Pure Appl. Math._ 7 (1954), 345–392, Section 1, pp. 345–349 (not read; unverified),
https://doi.org/10.1002/cpa.3160070206; L. C. Evans, *Partial Differential Equations*,
2nd ed., AMS, 2010, Section 7.3.2, pp. 422–423 (not read; unverified),
https://doi.org/10.1090/gsm/019. -/
def IsSymmetricHyperbolic {n m : ℕ} (T : ℝ)
    (A : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ j : Fin n, ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, t ∈ Set.Icc 0 T → (A j x t).IsSymm

/-- **Symmetric hyperbolic first-order linear system with a time coefficient.** Let $n$ and $m$
be natural numbers and $T$ a real number, and for $j = 0, 1, \dots, n$, $x \in \mathbb{R}^n$ and
$t \in \mathbb{R}$ let $A^j(x, t)$ be a real $m \times m$ matrix. The system
$A^0(x, t) \, \partial_t u + \sum_{j=1}^n A^j(x, t) \, \partial_{x_j} u + B(x, t) \, u = f(x, t)$
for an unknown $u : \mathbb{R}^n \times [0, T] \to \mathbb{R}^m$, with any lower-order
coefficients $B(x, t) \in \mathbb{R}^{m \times m}$ and source terms $f(x, t) \in \mathbb{R}^m$, is
symmetric hyperbolic when the matrices $A^0(x, t), A^1(x, t), \dots, A^n(x, t)$ are symmetric
for every $x \in \mathbb{R}^n$ and every $t \in [0, T]$, the set of $t$ with $0 \le t \le T$,
which is empty when $T < 0$, and a single $\theta > 0$ makes $A^0(x, t) - \theta I_m$ positive
semidefinite for all these $x$ and $t$, where $I_m$ is the $m \times m$ identity matrix and a
matrix $M$ is positive semidefinite when it is symmetric and $v^{\mathsf{T}} M v \ge 0$ for all
$v \in \mathbb{R}^m$.

Sources: K. O. Friedrichs, *Symmetric hyperbolic linear differential equations*,
_Comm. Pure Appl. Math._ 7 (1954), 345–392, Section 1, pp. 345–349 (not read; unverified),
https://doi.org/10.1002/cpa.3160070206; L. C. Evans, *Partial Differential Equations*,
2nd ed., AMS, 2010, Section 7.3.2, pp. 422–423 (not read; unverified),
https://doi.org/10.1090/gsm/019. -/
def IsSymmetricHyperbolicWithTimeCoeff {n m : ℕ} (T : ℝ)
    (A : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (A₀ : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, t ∈ Set.Icc 0 T → (A₀ x t).IsSymm) ∧
    IsSymmetricHyperbolic T A ∧
    ∃ θ : ℝ, 0 < θ ∧ ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
      t ∈ Set.Icc 0 T → (A₀ x t - θ • 1).PosSemidef

-- The value is the pair of `IsSymmetricHyperbolic` and `IsSymmetricHyperbolicWithTimeCoeff`,
-- which do not need the hypotheses `hn`, `hm` and `hT` that the statement keeps.
set_option linter.unusedVariables false in
/-- **Friedrichs symmetric hyperbolic first-order systems.** Let `n ≥ 1`, `m ≥ 1` and `T > 0`.
For spatial flux matrices `A¹, …, Aⁿ` and a time coefficient `A⁰` on `ℝⁿ × [0, T]`, this
bundles the two symmetric-hyperbolicity predicates: `P.1` says the system
`∂ₜu + ∑ j, Aʲ ∂_{xⱼ}u + Bu = f` is symmetric hyperbolic, and `P.2` says the generalized
system `A⁰ ∂ₜu + ∑ j, Aʲ ∂_{xⱼ}u + Bu = f` is. `P.1` holds exactly when all `Aʲ` are symmetric
everywhere on the strip. `P.2` holds exactly when `P.1` holds, `A⁰` is symmetric there, and one
`θ > 0` satisfies `A⁰ ≥ θI` throughout. The lower-order coefficient `B` and the
source `f` are unconstrained by symmetric hyperbolicity, so they are not binders. Symmetry
is `Matrix.IsSymm` (`Mᵀ = M`), and `A⁰ ≥ θI` is `(A⁰ - θ • 1).PosSemidef`, the Loewner
order (`Matrix.le_iff`).

Sources: K. O. Friedrichs, *Symmetric hyperbolic linear differential equations*,
_Comm. Pure Appl. Math._ 7 (1954), 345–392, Section 1, pp. 345–349,
https://doi.org/10.1002/cpa.3160070206; L. C. Evans, *Partial Differential Equations*,
2nd ed., AMS, 2010, Section 7.3.2, pp. 422–423, https://doi.org/10.1090/gsm/019. -/
@[nolint unusedArguments]
public def symmetricHyperbolic (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (T : ℝ)
    (hT : 0 < T)
    (A : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (A₀ : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin m) (Fin m) ℝ) :
    { P : Prop × Prop //
      (P.1 ↔ ∀ j : Fin n, ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
        t ∈ Set.Icc 0 T → (A j x t).IsSymm) ∧
      (P.2 ↔
        (∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, t ∈ Set.Icc 0 T → (A₀ x t).IsSymm) ∧
        (∀ j : Fin n, ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
          t ∈ Set.Icc 0 T → (A j x t).IsSymm) ∧
        ∃ θ : ℝ, 0 < θ ∧ ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
          t ∈ Set.Icc 0 T → (A₀ x t - θ • 1).PosSemidef) } :=
  ⟨(IsSymmetricHyperbolic T A, IsSymmetricHyperbolicWithTimeCoeff T A A₀), Iff.rfl, Iff.rfl⟩

end MathlibExt.Analysis.PDE.FriedrichsSymmetricHyperbolicWanted
