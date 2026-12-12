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
theorem and the Arrow–Enthoven quasiconcave programming theorem, with the lattice-theoretic
vocabulary (sublattices, strong set order, supermodularity, quasisupermodularity, single
crossing, increasing differences) they use.
-/

@[expose] public section

namespace WantedExt.Economics.MonotoneComparativeStaticsWanted

/-- A subset `S` of a lattice is a sublattice: `x ⊔ y ∈ S` and `x ⊓ y ∈ S` for all
`x, y ∈ S`.

Source: D. M. Topkis, Minimizing a Submodular Function on a Lattice (1978),
[doi:10.1287/opre.26.2.305](https://doi.org/10.1287/opre.26.2.305). -/
def IsSublatticeSet {α : Type*} [Lattice α] (S : Set α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S ∧ x ⊓ y ∈ S

/-- The strong set order `S ⊑ S'`: `x ⊓ x' ∈ S` and `x ⊔ x' ∈ S'` for all `x ∈ S` and
`x' ∈ S'`.

Source: P. Milgrom and C. Shannon, Monotone Comparative Statics (1994),
[doi:10.2307/2951479](https://doi.org/10.2307/2951479). -/
def StrongSetLE {X : Type*} [Lattice X] (S S' : Set X) : Prop :=
  ∀ x ∈ S, ∀ x' ∈ S', x ⊓ x' ∈ S ∧ x ⊔ x' ∈ S'

/-- A set-valued map `F` is ascending: `t ≤ t'` implies `F t ⊑ F t'` in the strong set order.

Source: D. M. Topkis (1978),
[doi:10.1287/opre.26.2.305](https://doi.org/10.1287/opre.26.2.305). -/
def IsAscending {X T : Type*} [Lattice X] [Preorder T] (F : T → Set X) : Prop :=
  ∀ t t' : T, t ≤ t' → StrongSetLE (F t) (F t')

/-- `f` is supermodular on `S`: `f x + f y ≤ f (x ⊔ y) + f (x ⊓ y)` for all `x, y ∈ S`.

Source: D. M. Topkis (1978),
[doi:10.1287/opre.26.2.305](https://doi.org/10.1287/opre.26.2.305). -/
def IsSupermodularOn {α : Type*} [Lattice α] (f : α → ℝ) (S : Set α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, f x + f y ≤ f (x ⊔ y) + f (x ⊓ y)

/-- `f` is submodular on `S`: `-f` is supermodular on `S`.

Source: D. M. Topkis (1978),
[doi:10.1287/opre.26.2.305](https://doi.org/10.1287/opre.26.2.305). -/
def IsSubmodularOn {α : Type*} [Lattice α] (f : α → ℝ) (S : Set α) : Prop :=
  IsSupermodularOn (fun z => -f z) S

/-- The minimizers of `f (·, t)` over the section `S_t = {x | (x, t) ∈ S}`:
`{x | (x, t) ∈ S ∧ ∀ y, (y, t) ∈ S → f (x, t) ≤ f (y, t)}`.

Source: D. M. Topkis (1978),
[doi:10.1287/opre.26.2.305](https://doi.org/10.1287/opre.26.2.305). -/
def argminSection {X T : Type*} (f : X × T → ℝ) (S : Set (X × T)) (t : T) : Set X :=
  {x | (x, t) ∈ S ∧ ∀ y, (y, t) ∈ S → f (x, t) ≤ f (y, t)}

/-- The maximizers of `f (·, t)` over the section `S_t = {x | (x, t) ∈ S}`:
`{x | (x, t) ∈ S ∧ ∀ y, (y, t) ∈ S → f (y, t) ≤ f (x, t)}`.

Source: D. M. Topkis (1978),
[doi:10.1287/opre.26.2.305](https://doi.org/10.1287/opre.26.2.305). -/
def argmaxSection {X T : Type*} (f : X × T → ℝ) (S : Set (X × T)) (t : T) : Set X :=
  {x | (x, t) ∈ S ∧ ∀ y, (y, t) ∈ S → f (y, t) ≤ f (x, t)}

/-- **Topkis's monotonicity theorem.** Let `X` and `T` be lattices, `S ⊆ X × T` a
sublattice and `f : S → ℝ`. If `f` is submodular on `S`, then
`t ↦ argmin_{x ∈ S_t} f (x, t)` is ascending on `T`; if `f` is supermodular on `S`, then
`t ↦ argmax_{x ∈ S_t} f (x, t)` is ascending on `T`.

Source: D. M. Topkis, Minimizing a Submodular Function on a Lattice, Operations Research
26(2):305–321 (1978), [doi:10.1287/opre.26.2.305](https://doi.org/10.1287/opre.26.2.305). -/
theorem_wanted topkis_monotonicity {X T : Type*} [Lattice X] [Lattice T]
    (S : Set (X × T)) (hS : IsSublatticeSet S) (f : X × T → ℝ) :
    (IsSubmodularOn f S → IsAscending (argminSection f S)) ∧
      (IsSupermodularOn f S → IsAscending (argmaxSection f S))

/-- The maximizers `M(g, S) = {x ∈ S | ∀ y ∈ S, g y ≤ g x}` of `g` over `S`.

Source: P. Milgrom and C. Shannon (1994),
[doi:10.2307/2951479](https://doi.org/10.2307/2951479). -/
def argmaxOn {X : Type*} (g : X → ℝ) (S : Set X) : Set X :=
  {x | x ∈ S ∧ ∀ y ∈ S, g y ≤ g x}

/-- `g` is quasisupermodular: for all `x, y`, `g (x ⊓ y) ≤ g x` implies `g y ≤ g (x ⊔ y)`,
and `g (x ⊓ y) < g x` implies `g y < g (x ⊔ y)`.

Source: P. Milgrom and C. Shannon (1994),
[doi:10.2307/2951479](https://doi.org/10.2307/2951479). -/
def IsQuasisupermodular {X : Type*} [Lattice X] (g : X → ℝ) : Prop :=
  ∀ x y : X, (g (x ⊓ y) ≤ g x → g y ≤ g (x ⊔ y)) ∧ (g (x ⊓ y) < g x → g y < g (x ⊔ y))

/-- `f` has the single crossing property in `(x; t)`: for `x ≤ x'` and `t ≤ t'`,
`f x t ≤ f x' t` implies `f x t' ≤ f x' t'`, and `f x t < f x' t` implies
`f x t' < f x' t'`.

Source: P. Milgrom and C. Shannon (1994),
[doi:10.2307/2951479](https://doi.org/10.2307/2951479). -/
def HasSingleCrossing {X T : Type*} [Preorder X] [Preorder T] (f : X → T → ℝ) : Prop :=
  ∀ x x' : X, ∀ t t' : T, x ≤ x' → t ≤ t' →
    (f x t ≤ f x' t → f x t' ≤ f x' t') ∧ (f x t < f x' t → f x t' < f x' t')

/-- `f` has increasing differences in `(x, t)`: for `x ≤ x'` and `t ≤ t'`,
`f x' t - f x t ≤ f x' t' - f x t'`.

Source: P. Milgrom and C. Shannon (1994),
[doi:10.2307/2951479](https://doi.org/10.2307/2951479). -/
def HasIncreasingDifferences {X T : Type*} [Preorder X] [Preorder T] (f : X → T → ℝ) :
    Prop :=
  ∀ x x' : X, ∀ t t' : T, x ≤ x' → t ≤ t' → f x' t - f x t ≤ f x' t' - f x t'

/-- **Milgrom–Shannon monotone comparative statics theorem.** Let `X` be a lattice, `T` a
partially ordered set and `f : X × T → ℝ`. Then `M(f (·, t), S) ⊑ M(f (·, t'), S')` for all
`t ≤ t'` and all `S ⊑ S'` if and only if every `f (·, t)` is quasisupermodular and `f`
satisfies the single crossing property in `(x; t)`. These conditions hold whenever every
`f (·, t)` is supermodular and `f` has increasing differences, and they are ordinal: they
hold for `φ ∘ f` exactly when they hold for `f`, for every strictly increasing `φ : ℝ → ℝ`.

Source: P. Milgrom and C. Shannon, Monotone Comparative Statics, Econometrica 62(1):157–180
(1994), [doi:10.2307/2951479](https://doi.org/10.2307/2951479). -/
theorem_wanted milgrom_shannon_monotone_comparative_statics {X T : Type*} [Lattice X]
    [PartialOrder T] (f : X → T → ℝ) :
    ((∀ t t' : T, ∀ S S' : Set X, t ≤ t' → StrongSetLE S S' →
        StrongSetLE (argmaxOn (fun x => f x t) S) (argmaxOn (fun x => f x t') S')) ↔
      ((∀ t, IsQuasisupermodular (fun x => f x t)) ∧ HasSingleCrossing f)) ∧
    ((∀ t, IsSupermodularOn (fun x => f x t) Set.univ) → HasIncreasingDifferences f →
      (∀ t, IsQuasisupermodular (fun x => f x t)) ∧ HasSingleCrossing f) ∧
    ∀ φ : ℝ → ℝ, StrictMono φ →
      (((∀ t, IsQuasisupermodular (fun x => φ (f x t))) ∧
          HasSingleCrossing (fun x t => φ (f x t))) ↔
        ((∀ t, IsQuasisupermodular (fun x => f x t)) ∧ HasSingleCrossing f))

/-- The nonnegative orthant `ℝⁿ₊ = {x | ∀ i, 0 ≤ x i}`.

Source: K. J. Arrow and A. C. Enthoven, Quasi-Concave Programming (1961),
[doi:10.2307/1911819](https://doi.org/10.2307/1911819). -/
def nonnegOrthant (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- The partial derivative `∂f/∂xⱼ (x) = Df(x) eⱼ`, the Fréchet derivative of `f` at `x`
applied to the `j`-th standard basis vector.

Source: K. J. Arrow and A. C. Enthoven (1961),
[doi:10.2307/1911819](https://doi.org/10.2307/1911819). -/
noncomputable def partialDeriv {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (j : Fin n) :
    ℝ :=
  fderiv ℝ f x (Pi.single j 1)

/-- The feasible set `{x ∈ ℝⁿ₊ | ∀ k, 0 ≤ g k x}` of the program.

Source: K. J. Arrow and A. C. Enthoven (1961),
[doi:10.2307/1911819](https://doi.org/10.2307/1911819). -/
def feasibleSet {n m : ℕ} (g : Fin m → (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ nonnegOrthant n ∧ ∀ k, 0 ≤ g k x}

/-- The partial derivative of the Lagrangian `L(x, μ) = f x + ∑ k, μ k * g k x` in `xⱼ`:
`∂L/∂xⱼ (x, μ) = ∂f/∂xⱼ (x) + ∑ k, μ k * ∂g k/∂xⱼ (x)`.
It is the partial derivative of `L` only where `f` and every `g k` are differentiable at `x`;
elsewhere `fderiv` is `0` by convention.

Source: K. J. Arrow and A. C. Enthoven (1961),
[doi:10.2307/1911819](https://doi.org/10.2307/1911819). -/
noncomputable def lagrangianPartial {n m : ℕ} (f : (Fin n → ℝ) → ℝ)
    (g : Fin m → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (μ : Fin m → ℝ) (j : Fin n) : ℝ :=
  partialDeriv f x j + ∑ k, μ k * partialDeriv (g k) x j

/-- `(x₀, μ)` satisfies the Karush–Kuhn–Tucker conditions: `x₀ ∈ ℝⁿ₊`, `μ ∈ ℝᵐ₊`,
`∂L/∂xⱼ (x₀, μ) ≤ 0` and `x₀ j * ∂L/∂xⱼ (x₀, μ) = 0` for all `j`, and `0 ≤ g k x₀` and
`μ k * g k x₀ = 0` for all `k`.

Source: K. J. Arrow and A. C. Enthoven (1961),
[doi:10.2307/1911819](https://doi.org/10.2307/1911819). -/
def IsKKTPoint {n m : ℕ} (f : (Fin n → ℝ) → ℝ) (g : Fin m → (Fin n → ℝ) → ℝ)
    (x₀ : Fin n → ℝ) (μ : Fin m → ℝ) : Prop :=
  x₀ ∈ nonnegOrthant n ∧ (∀ k, 0 ≤ μ k) ∧
    (∀ j, lagrangianPartial f g x₀ μ j ≤ 0) ∧
    (∀ j, x₀ j * lagrangianPartial f g x₀ μ j = 0) ∧
    (∀ k, 0 ≤ g k x₀) ∧ ∀ k, μ k * g k x₀ = 0

/-- **Arrow–Enthoven quasiconcave programming theorem.** Let `f, g 1, …, g m` be
quasiconcave on `ℝⁿ₊` and differentiable on an open set containing `ℝⁿ₊`, and let
`(x₀, μ)` satisfy the Karush–Kuhn–Tucker conditions for maximizing `f` subject to
`g k x ≥ 0` and `x ≥ 0`. Then `x₀` maximizes `f` over the feasible set provided one of:
(1) `∂f/∂xⱼ (x₀) < 0` for some `j`; (2) `∂f/∂xⱼ (x₀) > 0` for some `j` with `x j > 0` at some
feasible `x`; (3) `Df(x₀) ≠ 0` and `f` is twice differentiable on a neighborhood of `x₀`;
(4) `f` is concave on `ℝⁿ₊`.

Source: K. J. Arrow and A. C. Enthoven, Quasi-Concave Programming, Econometrica
29(4):779–800 (1961), [doi:10.2307/1911819](https://doi.org/10.2307/1911819). -/
theorem_wanted arrow_enthoven_quasiconcave_programming {n m : ℕ} (f : (Fin n → ℝ) → ℝ)
    (g : Fin m → (Fin n → ℝ) → ℝ)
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
