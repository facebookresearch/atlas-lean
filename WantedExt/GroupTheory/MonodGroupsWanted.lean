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

/-- `finitePoint t` is the point $[t : 1]$ of the real projective line, represented by
the nonzero vector $(t, 1)$. -/
def finitePoint (t : ℝ) : RealProjectiveLine :=
  Projectivization.mk ℝ ![t, 1] (by
    intro h
    have := congrFun h 1
    simp at this)

/-- `infinity` is the point $[1 : 0]$ of the real projective line, represented by
the nonzero vector $(1, 0)$. -/
def infinity : RealProjectiveLine :=
  Projectivization.mk ℝ ![1, 0] (by
    intro h
    have := congrFun h 0
    simp at this)

/-- For a subring `A` of `ℝ`, a matrix `m ∈ SL(2, A)` and a point `p` of the real projective
line `ℙ(ℝ²)`, `projectiveMap A m p` is the image of `p` under `m` read in `SL(2, ℝ)` through the
inclusion `A → ℝ`: its class in `PSL(2, ℝ)` acts on homogeneous coordinates by
$[v] \mapsto [m v]$. -/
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

/-- `detPair v w` is the determinant $v_0 w_1 - v_1 w_0$ of the two vectors
`v`, `w : Fin 2 → ℝ`. -/
def detPair (v w : Fin 2 → ℝ) : ℝ := v 0 * w 1 - v 1 * w 0

/-- For points `x`, `y`, `z` of the real projective line `ℙ(ℝ²)` with chosen representatives
$\hat x$, $\hat y$, $\hat z \in \mathbb{R}^2 \setminus \{0\}$ (`x.rep`, `y.rep`, `z.rep`),
`PositivelyOrdered x y z` holds when
$0 < \det(\hat x, \hat y)\,\det(\hat y, \hat z)\,\det(\hat z, \hat x)$, where
$\det(v, w) = v_0 w_1 - v_1 w_0$. -/
def PositivelyOrdered (x y z : RealProjectiveLine) : Prop :=
  0 < detPair x.rep y.rep * detPair y.rep z.rep * detPair z.rep x.rep

/-- `PreservesOrientation g` holds when, for every `x`, `y`, `z`,
`PositivelyOrdered x y z` implies `PositivelyOrdered (g x) (g y) (g z)`. -/
def PreservesOrientation (g : RealProjectiveLine ≃ₜ RealProjectiveLine) : Prop :=
  ∀ x y z, PositivelyOrdered x y z → PositivelyOrdered (g x) (g y) (g z)

/-- `closedArc a b` is the set `{x | x = a ∨ x = b ∨ PositivelyOrdered a x b}`:
the endpoints together with the points positively between them. -/
def closedArc (a b : RealProjectiveLine) : Set RealProjectiveLine :=
  {x | x = a ∨ x = b ∨ PositivelyOrdered a x b}

/-- For a subring `A` of `ℝ`, a homeomorphism `g` of the real projective line is projectively
piecewise over `A` when either `g = projectiveMap A m` on the whole line for some `m ∈ SL(2, A)`,
or there are `n` and points `a i ≠ b i` for `i < n`, all in `hyperbolicFixedPoints A`, such that
the closed arcs `{x | x = a i ∨ x = b i ∨ PositivelyOrdered (a i) x (b i)}` cover the line, no
point lies in the open arcs `{x | PositivelyOrdered (a i) x (b i)}` of two different indices, and
on each closed arc `g` agrees with `projectiveMap A m` for some `m ∈ SL(2, A)`. -/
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

/-- For a finite set `B` of reals and reals `x`, `y`, `SameRealPiece B x y` holds when
`x < b ↔ y < b` for every `b ∈ B`. -/
def SameRealPiece (B : Finset ℝ) (x y : ℝ) : Prop :=
  ∀ b ∈ B, (x < b ↔ y < b)

/-- For a subring `A` of `ℝ`, a homeomorphism `h` of `ℝ` is real-piecewise over `A` when there is a
finite set `B` of reals such that `finitePoint b ∈ hyperbolicFixedPoints A` for every `b ∈ B`,
where `finitePoint t` is the point $[t : 1]$ of the real projective line, and for every `x ∉ B`
there is `m ∈ SL(2, A)` with `finitePoint (h y) = projectiveMap A m (finitePoint y)` for every
`y ∉ B` such that `SameRealPiece B x y`. -/
def RealPiecewise (A : Subring ℝ) (h : ℝ ≃ₜ ℝ) : Prop :=
  ∃ B : Finset ℝ,
    (∀ b ∈ B, finitePoint b ∈ hyperbolicFixedPoints A) ∧
    ∀ x, x ∉ B → ∃ m : Matrix.SpecialLinearGroup (Fin 2) A,
      ∀ y, y ∉ B → SameRealPiece B x y →
        finitePoint (h y) = projectiveMap A m (finitePoint y)

/-- For a subring `A` of `ℝ` and a homeomorphism `h` of `ℝ`, `CompatibleAtInfinity A h` holds when,
if the point $[1 : 0]$ of the real projective line is not in `hyperbolicFixedPoints A`, there are
`m ∈ SL(2, A)` and `R > 0` with `finitePoint (h t) = projectiveMap A m (finitePoint t)` for every
real `t` with `R < |t|`, where `finitePoint t` is the point $[t : 1]$. It holds for every `h` when
$[1 : 0] \in$ `hyperbolicFixedPoints A`. -/
def CompatibleAtInfinity (A : Subring ℝ) (h : ℝ ≃ₜ ℝ) : Prop :=
  infinity ∉ hyperbolicFixedPoints A →
    ∃ (m : Matrix.SpecialLinearGroup (Fin 2) A) (R : ℝ), 0 < R ∧
      ∀ t, R < |t| → finitePoint (h t) = projectiveMap A m (finitePoint t)

/-- `homeomorphToPerm` is the group homomorphism defined by
`homeomorphToPerm g = g.toEquiv`; its underlying permutation satisfies
`homeomorphToPerm g x = g x` for every `g` and `x`. -/
def homeomorphToPerm :
    (RealProjectiveLine ≃ₜ RealProjectiveLine) →* Equiv.Perm RealProjectiveLine where
  toFun g := g.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

instance projectiveHomeomorphAction :
    MulAction (RealProjectiveLine ≃ₜ RealProjectiveLine) RealProjectiveLine :=
  MulAction.compHom RealProjectiveLine homeomorphToPerm

/-- For a subgroup `G` of the homeomorphisms of the real projective line, `infinityStabilizer G`
is the subgroup of the elements `g ∈ G` with `g [1 : 0] = [1 : 0]`: the intersection of `G` with the
stabilizer of the point $[1 : 0]$ for the action of homeomorphisms by evaluation. -/
def infinityStabilizer (G : Subgroup (RealProjectiveLine ≃ₜ RealProjectiveLine)) :
    Subgroup (RealProjectiveLine ≃ₜ RealProjectiveLine) :=
  G ⊓ MulAction.stabilizer (RealProjectiveLine ≃ₜ RealProjectiveLine) infinity

/-- For each subring `A` of `ℝ`, a subgroup `G A` of the homeomorphisms of the real projective line
and a subgroup `H A` of the homeomorphisms of `ℝ`, such that:

* `g ∈ G A` exactly when `g` preserves orientation (`PositivelyOrdered x y z` implies
  `PositivelyOrdered (g x) (g y) (g z)` for all `x`, `y`, `z`) and `ProjectivelyPiecewise A g`;
* `h ∈ H A` exactly when `h` is strictly increasing, `RealPiecewise A h` and
  `CompatibleAtInfinity A h`;
* `restriction A` is a group isomorphism from `infinityStabilizer (G A)` onto `H A` with
  `finitePoint (restriction A g t) = g (finitePoint t)` for every `g` and every real `t`, where
  `finitePoint t` is the point $[t : 1]$;
* `h ∈ H ⊤`, for the subring `ℝ` itself, exactly when `h` is strictly increasing and
  `RealPiecewise ⊤ h`. -/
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

/-- `ambientH groups = groups.H ⊤` is the ambient group $H(ℝ)$ of strictly increasing
real-line homeomorphisms `h` satisfying `RealPiecewise ⊤ h`. -/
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
