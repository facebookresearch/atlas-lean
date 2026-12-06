/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Group.Subsemigroup.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Algebraic.Defs

/-!
# The semilinear invariant problem

Fijalkow, Lefaucheux, Ohlmann, Ouaknine, Pouly and Worrell, *On the Monniaux Problem in Abstract
Interpretation*, SAS 2019, LNCS 11822, pp. 162–180 (Sections 1 and 3 of arXiv:1907.08257v1),
define the semilinear invariant problem: given square matrices `A₁, …, Aₖ` and points `x, y`
with algebraic entries, is there a semilinear set containing `x`, mapped into itself by every
`Aᵢ`, and avoiding `y`? It is the Monniaux problem for affine programs without guards.

* `HalfSpace`, `IsSemilinear`: semilinear subsets of `ℝⁿ`, as finite unions of finite
  intersections of half-spaces `{z | u ⬝ z ≥ a}` or `{z | u ⬝ z > a}` with real algebraic
  coefficients.
* `LinFormula`, `IsBooleanSemilinear`: the sets of real solutions of finite Boolean combinations
  of such linear inequalities.
* `realify`, `IsComplexSemilinear`: semilinear subsets of `ℂᵈ`, through `ℂᵈ ≅ ℝ²ᵈ`.
* `Instance`, `IsSeparatingInvariant`, `HasSeparatingInvariant`: instances, separating
  invariants and the question the problem asks.
* `Instance.IsReach`, `Instance.reachable`, `Instance.IsRobust`,
  `HasClosedSeparatingInvariant`, `OrbitInstance`: reach instances, robust instances, the
  closed variant and Orbit instances.
* `isSemilinear_iff_isBooleanSemilinear_and_not_isReach`: the two descriptions of semilinear
  sets agree, and a separating invariant exists only for non-reach instances.
-/

@[expose] public section

open Matrix

namespace Cslib.SemilinearInvariant

/-- A half-space constraint on `ℝⁿ`: the non-strict inequality `u ⬝ z ≥ a`, or the strict
inequality `u ⬝ z > a` when `strict` holds. -/
structure HalfSpace (n : ℕ) where
  /-- The coefficient vector `u`. -/
  u : Fin n → ℝ
  /-- The constant `a`. -/
  a : ℝ
  /-- Whether the inequality is strict (`>`) rather than non-strict (`≥`). -/
  strict : Bool

namespace HalfSpace

variable {n : ℕ}

/-- The coefficients of the constraint are real algebraic numbers. -/
def HasAlgebraicCoeffs (h : HalfSpace n) : Prop :=
  (∀ i, IsAlgebraic ℚ (h.u i)) ∧ IsAlgebraic ℚ h.a

/-- The set of points of `ℝⁿ` satisfying the constraint. -/
def carrier (h : HalfSpace n) : Set (Fin n → ℝ) :=
  {z | if h.strict then h.a < h.u ⬝ᵥ z else h.a ≤ h.u ⬝ᵥ z}

end HalfSpace

/-- A subset of `ℝⁿ` is *semilinear* if it is a finite union of polyhedra, each a finite
intersection of half-spaces `{z | u ⬝ z ≥ a}` or `{z | u ⬝ z > a}` whose coefficients `u` and
`a` are real algebraic numbers. -/
def IsSemilinear {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ P : List (List (HalfSpace n)), (∀ p ∈ P, ∀ h ∈ p, h.HasAlgebraicCoeffs) ∧
    S = ⋃ p ∈ P, ⋂ h ∈ p, h.carrier

/-- Finite Boolean combinations of linear inequalities `u ⬝ z ≥ a` and `u ⬝ z > a` on `ℝⁿ`. -/
inductive LinFormula (n : ℕ) where
  /-- A single linear inequality. -/
  | atom (h : HalfSpace n)
  /-- Negation. -/
  | not (φ : LinFormula n)
  /-- Conjunction. -/
  | and (φ ψ : LinFormula n)
  /-- Disjunction. -/
  | or (φ ψ : LinFormula n)

namespace LinFormula

variable {n : ℕ}

/-- Every linear inequality occurring in the formula has real algebraic coefficients. -/
def HasAlgebraicCoeffs : LinFormula n → Prop
  | atom h => h.HasAlgebraicCoeffs
  | not φ => φ.HasAlgebraicCoeffs
  | and φ ψ => φ.HasAlgebraicCoeffs ∧ ψ.HasAlgebraicCoeffs
  | or φ ψ => φ.HasAlgebraicCoeffs ∧ ψ.HasAlgebraicCoeffs

/-- The set of real solutions of the formula. -/
def solutions : LinFormula n → Set (Fin n → ℝ)
  | atom h => h.carrier
  | not φ => φ.solutionsᶜ
  | and φ ψ => φ.solutions ∩ ψ.solutions
  | or φ ψ => φ.solutions ∪ ψ.solutions

end LinFormula

/-- A subset of `ℝⁿ` is the set of real solutions of a finite Boolean combination of linear
inequalities with real algebraic coefficients. -/
def IsBooleanSemilinear {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ φ : LinFormula n, φ.HasAlgebraicCoeffs ∧ S = φ.solutions

/-- The identification of `ℂᵈ` with `ℝ²ᵈ`: real parts followed by imaginary parts. -/
def realify {d : ℕ} (z : Fin d → ℂ) : Fin (d + d) → ℝ :=
  Fin.append (fun i ↦ (z i).re) (fun i ↦ (z i).im)

/-- A subset of `ℂᵈ` is semilinear if its image in `ℝ²ᵈ` under `realify` is semilinear. -/
def IsComplexSemilinear {d : ℕ} (I : Set (Fin d → ℂ)) : Prop :=
  IsSemilinear (realify '' I)

/-- An instance of the semilinear invariant problem in dimension `d` with `k` matrices: square
matrices `A₁, …, Aₖ ∈ 𝔸^{d×d}` and points `x, y ∈ 𝔸ᵈ`, where `𝔸 ⊆ ℂ` is the field of algebraic
numbers. The source encodes each algebraic number by its minimal polynomial over `ℤ` and a
numerical approximation isolating that root; here the numbers themselves are recorded. -/
structure Instance (d k : ℕ) where
  /-- The matrices `A₁, …, Aₖ`. -/
  A : Fin k → Matrix (Fin d) (Fin d) ℂ
  /-- The initial point `x`. -/
  x : Fin d → ℂ
  /-- The target point `y`. -/
  y : Fin d → ℂ
  /-- The entries of every `Aᵢ` are algebraic numbers. -/
  algebraic_A : ∀ i p q, IsAlgebraic ℚ (A i p q)
  /-- The entries of `x` are algebraic numbers. -/
  algebraic_x : ∀ p, IsAlgebraic ℚ (x p)
  /-- The entries of `y` are algebraic numbers. -/
  algebraic_y : ∀ p, IsAlgebraic ℚ (y p)

namespace Instance

variable {d k : ℕ}

/-- `P` is a *reach instance*: `M x = y` for some `M` in the semigroup generated by
`A₁, …, Aₖ`. Otherwise it is a *non-reach instance*. -/
def IsReach (P : Instance d k) : Prop :=
  ∃ M ∈ Subsemigroup.closure (Set.range P.A), M *ᵥ P.x = P.y

/-- The points reachable from `x`: the images `M x` for `M` in the monoid generated by
`A₁, …, Aₖ` (the identity giving `x` itself). -/
def reachable (P : Instance d k) : Set (Fin d → ℂ) :=
  {z | ∃ M ∈ Submonoid.closure (Set.range P.A), M *ᵥ P.x = z}

/-- `P` is *robust*: the target `y` does not lie in the closure of the set of points reachable
from `x`. -/
def IsRobust (P : Instance d k) : Prop :=
  P.y ∉ closure P.reachable

end Instance

/-- Instances with a single matrix (`k = 1`) are *Orbit instances*. -/
abbrev OrbitInstance (d : ℕ) := Instance d 1

/-- A *separating invariant* for the instance `P` is a semilinear set `I ⊆ ℂᵈ` with `x ∈ I`,
`Aᵢ I ⊆ I` for every `i`, and `y ∉ I`. -/
def IsSeparatingInvariant {d k : ℕ} (P : Instance d k) (I : Set (Fin d → ℂ)) : Prop :=
  IsComplexSemilinear I ∧ P.x ∈ I ∧ (∀ i, Set.MapsTo (P.A i).mulVec I I) ∧ P.y ∉ I

/-- The *semilinear invariant problem* asks, for an instance `P`, whether a separating
invariant exists (Fijalkow, Lefaucheux, Ohlmann, Ouaknine, Pouly and Worrell, SAS 2019,
Section 3). -/
def HasSeparatingInvariant {d k : ℕ} (P : Instance d k) : Prop :=
  ∃ I, IsSeparatingInvariant P I

/-- The closed variant of the problem: a topologically closed separating invariant exists. -/
def HasClosedSeparatingInvariant {d k : ℕ} (P : Instance d k) : Prop :=
  ∃ I, IsClosed I ∧ IsSeparatingInvariant P I

/-- **Semilinear invariant problem.** A subset of `ℝⁿ` is semilinear if it is a finite union of
polyhedra, each a finite intersection of half-spaces `u ⬝ z ≥ a` or `u ⬝ z > a` with real
algebraic `u`, `a` (`IsSemilinear`); equivalently, it is the set of real solutions of a finite
Boolean combination of linear inequalities with real algebraic coefficients
(`IsBooleanSemilinear`). Subsets of `ℂᵈ` are semilinear through `ℂᵈ ≅ ℝ²ᵈ`. An instance consists
of square matrices `A₁, …, Aₖ ∈ 𝔸^{d×d}` and points `x, y ∈ 𝔸ᵈ` over the algebraic numbers `𝔸`
(`Instance`). A semilinear set `I ⊆ ℂᵈ` is a separating invariant if `x ∈ I`, `Aᵢ I ⊆ I` for
every `i` and `y ∉ I` (`IsSeparatingInvariant`); the problem asks whether one exists
(`HasSeparatingInvariant`). A separating invariant can exist only for a non-reach instance, one
where no `M` in the semigroup generated by `A₁, …, Aₖ` has `M x = y`. Source: N. Fijalkow,
E. Lefaucheux, P. Ohlmann, J. Ouaknine, A. Pouly and J. Worrell, *On the Monniaux Problem in
Abstract Interpretation*, SAS 2019, LNCS 11822, pp. 162–180, Sections 1 and 3 of
arXiv:1907.08257v1. -/
public theorem_wanted isSemilinear_iff_isBooleanSemilinear_and_not_isReach :
    (∀ (n : ℕ) (S : Set (Fin n → ℝ)), IsSemilinear S ↔ IsBooleanSemilinear S) ∧
      ∀ (d k : ℕ) (P : Instance d k), HasSeparatingInvariant P → ¬ P.IsReach

end Cslib.SemilinearInvariant
