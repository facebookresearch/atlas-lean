/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Data.Finset.Basic

@[expose] public section

namespace MathlibExt.GroupTheory.MonodGroupsWanted

noncomputable section

abbrev RealProjectiveLine := Projectivization ℝ (Fin 2 → ℝ)

def finitePoint (t : ℝ) : RealProjectiveLine :=
  Projectivization.mk ℝ ![t, 1] (by
    intro h
    have := congrFun h 1
    simp at this)

def infinity : RealProjectiveLine :=
  Projectivization.mk ℝ ![1, 0] (by
    intro h
    have := congrFun h 0
    simp at this)

/-- The PSL action, using an SL representative and the inclusion of coefficients into ℝ. -/
def projectiveMap (A : Subring ℝ) (m : Matrix.SpecialLinearGroup (Fin 2) A)
    (p : RealProjectiveLine) : RealProjectiveLine :=
  (Matrix.SpecialLinearGroup.map A.subtype m :
    Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) • p

/-- The hyperbolic fixed points of `A`: the points `p` of the real projective line with
`projectiveMap A m p = p` for some `m ∈ SL(2, A)` whose trace, read in `ℝ`, satisfies
`2 < |m 0 0 + m 1 1|`. -/
def hyperbolicFixedPoints (A : Subring ℝ) : Set RealProjectiveLine :=
  {p | ∃ m : Matrix.SpecialLinearGroup (Fin 2) A,
    2 < |(m 0 0 : ℝ) + (m 1 1 : ℝ)| ∧ projectiveMap A m p = p}

def detPair (v w : Fin 2 → ℝ) : ℝ := v 0 * w 1 - v 1 * w 0

/-- The positive cyclic order on ℝ ∪ {∞}, expressed in homogeneous coordinates. -/
def PositivelyOrdered (x y z : RealProjectiveLine) : Prop :=
  0 < detPair x.rep y.rep * detPair y.rep z.rep * detPair z.rep x.rep

def PreservesOrientation (g : RealProjectiveLine ≃ₜ RealProjectiveLine) : Prop :=
  ∀ x y z, PositivelyOrdered x y z → PositivelyOrdered (g x) (g y) (g z)

def closedArc (a b : RealProjectiveLine) : Set RealProjectiveLine :=
  {x | x = a ∨ x = b ∨ PositivelyOrdered a x b}

/-- Closed arcs cover the circle and have disjoint open interiors. A global piece is allowed. -/
def ProjectivelyPiecewise (A : Subring ℝ)
    (g : RealProjectiveLine ≃ₜ RealProjectiveLine) : Prop :=
  (∃ m : Matrix.SpecialLinearGroup (Fin 2) A, ∀ x, g x = projectiveMap A m x) ∨
  ∃ (n : ℕ) (a b : Fin n → RealProjectiveLine),
    (∀ i, a i ≠ b i ∧ a i ∈ hyperbolicFixedPoints A ∧ b i ∈ hyperbolicFixedPoints A) ∧
    (∀ x, ∃ i, x ∈ closedArc (a i) (b i)) ∧
    (∀ i j, i ≠ j → ∀ x,
      ¬ (PositivelyOrdered (a i) x (b i) ∧ PositivelyOrdered (a j) x (b j))) ∧
    (∀ i, ∃ m : Matrix.SpecialLinearGroup (Fin 2) A,
      ∀ x ∈ closedArc (a i) (b i), g x = projectiveMap A m x)

/-- Points outside the breakpoint set lie in the same interval when all comparisons agree. -/
def SameRealPiece (B : Finset ℝ) (x y : ℝ) : Prop :=
  ∀ b ∈ B, (x < b ↔ y < b)

/-- Equality on the open pieces extends to their endpoints by continuity. -/
def RealPiecewise (A : Subring ℝ) (h : ℝ ≃ₜ ℝ) : Prop :=
  ∃ B : Finset ℝ,
    (∀ b ∈ B, finitePoint b ∈ hyperbolicFixedPoints A) ∧
    ∀ x, x ∉ B → ∃ m : Matrix.SpecialLinearGroup (Fin 2) A,
      ∀ y, y ∉ B → SameRealPiece B x y →
        finitePoint (h y) = projectiveMap A m (finitePoint y)

/-- If infinity is not an allowed breakpoint, a single formula must work on both tails. -/
def CompatibleAtInfinity (A : Subring ℝ) (h : ℝ ≃ₜ ℝ) : Prop :=
  infinity ∉ hyperbolicFixedPoints A →
    ∃ (m : Matrix.SpecialLinearGroup (Fin 2) A) (R : ℝ), 0 < R ∧
      ∀ t, R < |t| → finitePoint (h t) = projectiveMap A m (finitePoint t)

def homeomorphToPerm :
    (RealProjectiveLine ≃ₜ RealProjectiveLine) →* Equiv.Perm RealProjectiveLine where
  toFun g := g.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

instance projectiveHomeomorphAction :
    MulAction (RealProjectiveLine ≃ₜ RealProjectiveLine) RealProjectiveLine :=
  MulAction.compHom RealProjectiveLine homeomorphToPerm

/-- The infinity stabilizer inside G, viewed as a subgroup of projective homeomorphisms. -/
def infinityStabilizer (G : Subgroup (RealProjectiveLine ≃ₜ RealProjectiveLine)) :
    Subgroup (RealProjectiveLine ≃ₜ RealProjectiveLine) :=
  G ⊓ MulAction.stabilizer (RealProjectiveLine ≃ₜ RealProjectiveLine) infinity

/-- The defining groups, together with their identification by restriction to the real chart. -/
structure MonodGroups where
  G : Subring ℝ → Subgroup (RealProjectiveLine ≃ₜ RealProjectiveLine)
  mem_G : ∀ (A : Subring ℝ) (g : RealProjectiveLine ≃ₜ RealProjectiveLine),
    g ∈ G A ↔ PreservesOrientation g ∧ ProjectivelyPiecewise A g
  H : Subring ℝ → Subgroup (ℝ ≃ₜ ℝ)
  mem_H : ∀ (A : Subring ℝ) (h : ℝ ≃ₜ ℝ),
    h ∈ H A ↔ StrictMono h ∧ RealPiecewise A h ∧ CompatibleAtInfinity A h
  restriction : ∀ A : Subring ℝ, infinityStabilizer (G A) ≃* H A
  restriction_apply : ∀ (A : Subring ℝ) (g : infinityStabilizer (G A)) (t : ℝ),
    finitePoint ((restriction A g : ℝ ≃ₜ ℝ) t) =
      (g : RealProjectiveLine ≃ₜ RealProjectiveLine) (finitePoint t)
  mem_ambient : ∀ h : ℝ ≃ₜ ℝ,
    h ∈ H ⊤ ↔ StrictMono h ∧ RealPiecewise ⊤ h

abbrev ambientH (groups : MonodGroups) : Subgroup (ℝ ≃ₜ ℝ) := groups.H ⊤

/-- **Monod's groups of piecewise projective homeomorphisms.** For every unital subring
A of ℝ, G(A) consists exactly of the orientation-preserving homeomorphisms of the real
projective line that are PSL₂(A) on a finite interval partition with endpoints at hyperbolic
fixed points. H(A) is its infinity stabilizer, identified by restriction with a subgroup of
orientation-preserving real-line homeomorphisms having finitely many permitted breakpoints.
The notation H means H(ℝ).

SL representatives are mapped into ℝ before applying Mathlib's PSL action; hyperbolicity
means absolute trace greater than 2. The empty-breakpoint case is a global projective map.
The real-line description includes the infinity convention from the projective definition:
when infinity is not a hyperbolic fixed point, the two tails must share one PSL₂(A) formula.
For A = ℝ this condition is unnecessary, as stated by `mem_ambient`.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction".
https://doi.org/10.1073/pnas.1218426110; https://arxiv.org/abs/1209.5229v2. -/
public def_wanted monodGroups : MonodGroups

end

end MathlibExt.GroupTheory.MonodGroupsWanted
