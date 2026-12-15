/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-! # Kleinian groups in the upper half-space model -/

public section

noncomputable section

open scoped ComplexConjugate MatrixGroups NNReal

namespace MathlibExt.Hyperbolic

/-- The upper half-space coordinates $(z,t)$ of hyperbolic three-space, with $z \in \mathbb C$
and $t > 0$. This type carries the subspace topology of these coordinates. -/
abbrev UpperHalfSpace3 := ℂ × Set.Ioi (0 : ℝ)

/-- The ideal compactification of upper half-space, with finite points $(z,t)$ for $t \ge 0$
and one point at infinity. The ideal boundary is the plane $t=0$ together with infinity. -/
abbrev CompactifiedHalfSpace3 := OnePoint (ℂ × ℝ≥0)

/-- **Kleinian group.** A subgroup of $\mathrm{PSL}_2(\mathbb C)$ with discrete subspace topology.
The topology on the ambient group is the quotient of the matrix topology on $\mathrm{SL}_2$.

Source: [M. Kapovich, *Kleinian Groups in Higher Dimensions*
(§2, Definition 2.1, p. 488)][kapovich2007kleinian]. -/
def KleinianGroup : Type := {Γ : Subgroup PSL(2, ℂ) // DiscreteTopology Γ}

namespace KleinianGroup

/-- The Möbius action of $\mathrm{PSL}_2(\mathbb C)$ on the Riemann sphere, transported from
its projective-line action. This is bundled rather than installed as a global instance. -/
abbrev boundaryMobiusAction : MulAction PSL(2, ℂ) (OnePoint ℂ) :=
  (OnePoint.equivProjectivization ℂ).mulAction PSL(2, ℂ)

private def denominator (A : SL(2, ℂ)) (x : UpperHalfSpace3) : ℝ :=
  Complex.normSq (A 1 0 * x.1 + A 1 1) + Complex.normSq (A 1 0) * (x.2.val ^ 2)

private theorem denominator_pos (A : SL(2, ℂ)) (x : UpperHalfSpace3) : 0 < denominator A x := by
  by_cases hc : A 1 0 = 0
  · have hdet : A 0 0 * A 1 1 = 1 := by
      simpa only [Matrix.det_fin_two, hc, mul_zero, sub_zero] using A.det_coe
    have hd : A 1 1 ≠ 0 := by
      intro h
      rw [h, mul_zero] at hdet
      exact zero_ne_one hdet
    simpa [denominator, hc, Complex.normSq_zero] using Complex.normSq_pos.mpr hd
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _)
      (mul_pos (Complex.normSq_pos.mpr hc) (sq_pos_of_pos x.2.prop))

/-- The Poincaré extension formula at $(z,t)$ for a determinant-one matrix with rows
$(a,b)$ and $(c,d)$. With $D = |cz+d|^2 + |c|^2t^2$, the coordinates are
$(( (az+b)\overline{cz+d} + a\overline c t^2)/D, t/D)$. -/
def upperHalfSpaceImage (A : SL(2, ℂ)) (x : UpperHalfSpace3) : UpperHalfSpace3 :=
  let z := x.1
  let t := x.2.val
  let D := denominator A x
  ⟨((A 0 0 * z + A 0 1) * conj (A 1 0 * z + A 1 1) + A 0 0 * conj (A 1 0) * (t : ℂ)^2) / D,
    ⟨t / D, div_pos x.2.prop (denominator_pos A x)⟩⟩

/-- The inclusion of the Riemann sphere in compactified upper half-space, mapping finite
$z$ to $(z,0)$ and infinity to infinity. -/
def idealBoundary : OnePoint ℂ → CompactifiedHalfSpace3 :=
  OnePoint.map fun z ↦ (z, (0 : ℝ≥0))

private def interiorPoint (x : UpperHalfSpace3) : CompactifiedHalfSpace3 :=
  OnePoint.some (x.1, (⟨x.2.val, x.2.prop.le⟩ : ℝ≥0))

/-- **Limit set of a Kleinian group at a basepoint.** In compactified upper half-space, take the
closure of the orbit of an interior point $x$ and restrict it to the ideal sphere. The orbit
is enumerated by all determinant-one lifts of elements of the subgroup.

Source: [M. Kapovich, *Kleinian Groups in Higher Dimensions* (§2, p. 488)][kapovich2007kleinian]. -/
def limitSetAt (Γ : KleinianGroup) (x : UpperHalfSpace3) : Set (OnePoint ℂ) :=
  idealBoundary ⁻¹' closure (Set.range fun A :
    {A : SL(2, ℂ) // QuotientGroup.mk' (Subgroup.center SL(2, ℂ)) A ∈ Γ.val} ↦
    interiorPoint (upperHalfSpaceImage A.val x))

/-- **Limit set of a Kleinian group**, defined using the basepoint $(0,1)$ in upper half-space. -/
def limitSet (Γ : KleinianGroup) : Set (OnePoint ℂ) :=
  Γ.limitSetAt (0, ⟨1, zero_lt_one⟩)

/-- **Domain of discontinuity of a Kleinian group**: the complement of its limit set on the
Riemann sphere. -/
def discontinuityDomain (Γ : KleinianGroup) : Set (OnePoint ℂ) := Γ.limitSetᶜ

/-- **Elementary Kleinian group.** A Kleinian group is elementary if its limit set is finite.
Non-elementary means the negation of this predicate. -/
def IsElementary (Γ : KleinianGroup) : Prop := Γ.limitSet.Finite

end KleinianGroup

end MathlibExt.Hyperbolic
