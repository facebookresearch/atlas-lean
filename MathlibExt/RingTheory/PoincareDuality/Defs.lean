/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Basic.Real.Basic

/-!
# Poincaré duality algebras, hard Lefschetz and Hodge–Riemann

Following K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*,
Ann. of Math. 188 (2018), Section 7.1: a commutative `ℝ`-algebra `R` graded by subspaces
`A q`, `q : ℕ`, together with a linear functional `deg : R → ℝ`, is a *Poincaré duality algebra
of dimension `r`* if the grading is multiplicative, every `A q` is finite dimensional, `A q = 0`
for `q > r`, `deg` vanishes off `A r`, and for every `q ≤ r` the pairing
`A q × A (r - q) → ℝ`, `(a, b) ↦ deg (a b)`, has trivial left kernel.

For `ℓ ∈ R` (in practice `ℓ ∈ A 1`), the algebra satisfies the *hard Lefschetz property*
`HL(ℓ)` if multiplication by `ℓ ^ (r - 2 q)` is a bijection `A q → A (r - q)` for every
`q ≤ r / 2`, and the *Hodge–Riemann relations* `HR(ℓ)` if for every `q ≤ r / 2` the form
`(a, b) ↦ (-1) ^ q deg (a ℓ ^ (r - 2 q) b)` is positive definite on the primitive subspace
`{a ∈ A q | ℓ ^ (r - 2 q + 1) a = 0}`.
-/

@[expose] public section

namespace MathlibExt.RingTheory.PoincareDuality

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- **Poincaré duality algebra of dimension `r`.** Let `R` be a commutative
$\mathbb{R}$-algebra, `A` a family of real subspaces $A^k$ (`A k`) of `R` indexed by
$k \in \mathbb{N}$, `r` a natural number and `deg` $: R \to \mathbb{R}$ a linear map.
`IsPoincareDualityAlgebra A r deg` says: the $A^k$ grade `R` as an internal direct sum,
$1 \in A^0$, $ab \in A^{p+q}$ for $p, q \in \mathbb{N}$, $a \in A^p$ and $b \in A^q$, every $A^k$
is finite dimensional, $A^k = 0$ for $k > r$, the functional `deg` vanishes on $A^k$ for
$k \ne r$, and
for every $q \le r$ an element $a \in A^q$ with $\deg(ab) = 0$ for all $b \in A^{r-q}$ is zero.

Source: K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of
Math. 188 (2018), Definition 7.1. -/
structure IsPoincareDualityAlgebra (A : ℕ → Submodule ℝ R) (r : ℕ) (deg : R →ₗ[ℝ] ℝ) :
    Prop where
  isInternal : DirectSum.IsInternal A
  one_mem : (1 : R) ∈ A 0
  mul_mem : ∀ {p q : ℕ} {a b : R}, a ∈ A p → b ∈ A q → a * b ∈ A (p + q)
  finiteDimensional : ∀ q, FiniteDimensional ℝ (A q)
  eq_bot_of_lt : ∀ q, r < q → A q = ⊥
  deg_eq_zero : ∀ q, q ≠ r → ∀ a ∈ A q, deg a = 0
  eq_zero_of_deg_mul : ∀ q, q ≤ r → ∀ a ∈ A q, (∀ b ∈ A (r - q), deg (a * b) = 0) → a = 0

/-- **Hard Lefschetz property $\mathrm{HL}(\ell)$.** Let `R` be a commutative
$\mathbb{R}$-algebra, `A` a family of real subspaces $A^k$ (`A k`) of `R` indexed by
$k \in \mathbb{N}$, `r` a natural number and $\ell \in R$. `HardLefschetz A r ℓ` says: for
every $q$ with $2q \le r$, every $b \in A^{r-q}$ is $\ell^{r-2q} a$ for exactly one $a \in A^q$.

Source: K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of
Math. 188 (2018), Definition 7.4 (1). -/
def HardLefschetz (A : ℕ → Submodule ℝ R) (r : ℕ) (ℓ : R) : Prop :=
  ∀ q, 2 * q ≤ r → ∀ b ∈ A (r - q), ∃! a : R, a ∈ A q ∧ ℓ ^ (r - 2 * q) * a = b

/-- **Hodge–Riemann relations $\mathrm{HR}(\ell)$.** Let `R` be a commutative
$\mathbb{R}$-algebra, `A` a family of real subspaces $A^k$ (`A k`) of `R` indexed by
$k \in \mathbb{N}$, `r` a natural number, `deg` $: R \to \mathbb{R}$ a linear map and
$\ell \in R$. `HodgeRiemann A r deg ℓ` says: for every $q$ with $2q \le r$ and every nonzero
$a \in A^q$ with $\ell \cdot \ell^{r-2q} a = 0$, $(-1)^q \deg(a\,\ell^{r-2q} a) > 0$.

Source: K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of
Math. 188 (2018), Definition 7.4 (2). -/
def HodgeRiemann (A : ℕ → Submodule ℝ R) (r : ℕ) (deg : R →ₗ[ℝ] ℝ) (ℓ : R) : Prop :=
  ∀ q, 2 * q ≤ r → ∀ a ∈ A q, a ≠ 0 → ℓ * (ℓ ^ (r - 2 * q) * a) = 0 →
    0 < (-1 : ℝ) ^ q * deg (a * (ℓ ^ (r - 2 * q) * a))

/-- **The Hodge–Riemann form.** Let `R` be a commutative $\mathbb{R}$-algebra, `A` a family
of real subspaces $A^k$ (`A k`) of `R` indexed by $k \in \mathbb{N}$, `r` a natural number,
`deg` $: R \to \mathbb{R}$ a linear map, $\ell \in R$ and $q \in \mathbb{N}$. The real bilinear
form $Q^q(a, b) = (-1)^q \deg(a\,\ell^{r-2q} b)$ on $A^q$, where $r - 2q$ is truncated
subtraction in $\mathbb{N}$ (it is $0$ when $2q > r$).

Source: K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of
Math. 188 (2018), Definition 7.3 (2). -/
def hodgeRiemannForm (A : ℕ → Submodule ℝ R) (r : ℕ) (deg : R →ₗ[ℝ] ℝ) (ℓ : R) (q : ℕ) :
    LinearMap.BilinForm ℝ (A q) :=
  LinearMap.mk₂ ℝ (fun a b => (-1 : ℝ) ^ q * deg ((a : R) * (ℓ ^ (r - 2 * q) * (b : R))))
    (fun a a' b => by simp [add_mul, mul_add])
    (fun c a b => by simp [mul_left_comm])
    (fun a b b' => by simp [mul_add])
    (fun c a b => by simp [mul_left_comm])

end MathlibExt.RingTheory.PoincareDuality
