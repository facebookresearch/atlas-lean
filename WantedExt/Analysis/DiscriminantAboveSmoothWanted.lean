/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

/-! # A projection can have a discriminant value above which the hypersurface is smooth -/

@[expose] public section

namespace WantedExt.Analysis.DiscriminantAboveSmoothWanted

-- The defining function $(z, w) \mapsto w^2 - z$ of the hypersurface.
private def hypFunc : (ℂ × ℂ) → ℂ := fun p => p.2 ^ 2 - p.1

-- The hypersurface $w^2 - z = 0$ in $\mathbb{C}^2$, with coordinates $(z, w)$.
private def hypersurface : Set (ℂ × ℂ) := {p | hypFunc p = 0}

-- The singular locus: the points of the hypersurface where the Fréchet derivative vanishes.
private def singularLocus : Set (ℂ × ℂ) :=
  {p ∈ hypersurface | HasFDerivAt hypFunc (0 : (ℂ × ℂ) →L[ℂ] ℂ) p}

-- The fiber over $z$: the second coordinates of the hypersurface points above $z$.
private def fiber (z : ℂ) : Set ℂ := {w | (z, w) ∈ hypersurface}

-- The discriminant set of the projection $(z, w) \mapsto z$: the values $z$ above which the
-- fiber polynomial $X^2 - z$ has fewer than two distinct roots (the distinct-root convention).
private noncomputable def discriminantSet : Set ℂ :=
  {z | (Polynomial.X ^ 2 - Polynomial.C z : Polynomial ℂ).roots.toFinset.card < 2}

-- The inverse image in the hypersurface of the discriminant set.
private def discriminantPreimage : Set (ℂ × ℂ) := {p ∈ hypersurface | p.1 ∈ discriminantSet}

/-- **A projection can have a discriminant value above which the hypersurface is smooth.** In
coordinates $(z,w) \in \mathbb{C}^2$, the hypersurface $w^2 - z = 0$ has no singular points: it
is the graph $z = w^2$ over the $w$-coordinate. For the projection $(z,w) \mapsto z$, however,
every nonzero fiber has two distinct points, while the fiber at $z = 0$ has only one. With the
distinct-root convention, the discriminant set of this projection is $\{0\}$, so its inverse
image $\{(0,0)\}$ in the hypersurface strictly contains the (empty) singular locus.

Source: Jiří Lebl, *Tasty Bits of Several Complex Variables*, v4.5 (December 9, 2026), §6.6,
Example 6.6.4 and Figure 6.6, p. 190; the distinct-root convention is in §6.3, Theorem 6.3.3 and
the discussion on pp. 178–180. -/
public theorem_wanted discriminant_above_smooth :
    singularLocus = ∅ ∧
    hypersurface = Set.range (fun w : ℂ => (w ^ 2, w)) ∧
    (∀ z : ℂ, z ≠ 0 → ∃ a b : ℂ, a ≠ b ∧ fiber z = {a, b}) ∧
    fiber 0 = {0} ∧
    discriminantSet = {0} ∧
    discriminantPreimage = {(0, 0)} ∧
    singularLocus ⊂ discriminantPreimage

end WantedExt.Analysis.DiscriminantAboveSmoothWanted
