/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import MathlibExt.Analysis.CStarAlgebra.PointNormAction.CovariantRepresentation

/-! # Kazhdan constants for finite groups -/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GroupTheory

universe u

/-- The real numbers attained by the maximum `S`-displacement of a unit vector in a unitary
representation of the discrete group `G` on a complex Hilbert space, with no nonzero invariant
vector. The Hilbert spaces are taken in the universe of `G`. The unit vector ensures that the
space is nonzero. `hS` is needed to take the maximum over the finite set `S`. -/
noncomputable def kazhdanDisplacements (G : Type u) [Group G] (S : Finset G)
    (hS : S.Nonempty) : Set ℝ :=
  letI : TopologicalSpace G := ⊥
  {d | ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (π : StronglyContinuousUnitaryRepresentation G H) (v : H),
      ‖v‖ = 1 ∧
      (∀ x : H, (∀ g : G, (π.toMonoidHom g : H →L[ℂ] H) x = x) → x = 0) ∧
      d = S.sup' hS (fun s => ‖(π.toMonoidHom s : H →L[ℂ] H) v - v‖)}

/-- **Kazhdan constant of a finite group with respect to a subset.** The infimum of
$\max_{s\in S}\|\pi(s)v-v\|$ over unitary representations with no nonzero invariant vector,
and unit vectors $v$. Here `S` is a nonempty finite subset, and `G` is finite of order at least
2 (`Fintype` and `Nontrivial`). Those group hypotheses delimit the definition's domain;
without `Nontrivial`, the trivial group would have an empty displacement set.

Source: M. Neuhauser, *Kazhdan Constants for Compact Groups*,
[author copy](https://www.math.tugraz.at/~neuhauser/tmp/compact.pdf), p. 1, for the opening
definitions of $\kappa_G(Q,\pi)$ and $\kappa_G(Q)$ for separable representation spaces. -/
noncomputable def kazhdanConstant (G : Type u) [Group G] [_finite : Fintype G]
    [_nontrivial : Nontrivial G] (S : Finset G) (hS : S.Nonempty) : ℝ :=
  sInf (kazhdanDisplacements G S hS)

end MathlibExt.GroupTheory
