/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Bourgain's bush argument and the Kakeya dimension lower bound

Bourgain's geometric bush argument bounds from below the volume of a union of
direction-separated `δ`-tubes in `ℝ^d`, and from that bound every Kakeya set in `ℝ^d` has
Hausdorff dimension at least `(d + 1) / 2`.

## Main definitions

* `tube`: the cylinder of cross-sectional radius `δ` and length `1` about a unit direction.
* `IsKakeya`: a set containing a unit segment in every direction, centred at some point.

## Main statements

* `bourgain_bush_tube_bound`: a finite family of tubes with `δ`-separated directions has
  union of measure at least `c_d √(#tubes) δ^(d-1)`.
* `kakeya_dimH_ge_half_dim_add_one`: every Kakeya set in `ℝ^d` has Hausdorff dimension at
  least `(d + 1) / 2`.

Both are stated, not proved.

## Implementation notes

* A tube is the cylinder `{x : |⟪x - a, ω⟫| ≤ 1/2 ∧ ‖(x - a) - ⟪x - a, ω⟫ ω‖ ≤ δ}` about the
  segment of length `1` through `a` in the unit direction `ω`, which is the page's
  "cylindrical tube of cross-sectional radius `δ` and length `1`"; the centre `a` is free, so
  the family is a family of tubes rather than of directions alone.
* The tubes are indexed by a finite type, and the separation hypothesis is on the directions
  of distinct indices, which forces those directions to be distinct and so makes the index
  count the tubes, as the source's `|𝒯|` does.
* The volume bound is compared in `ℝ≥0∞` through `ENNReal.ofReal`, and `√` is
  `Real.sqrt`, so no measurability of the union is assumed: the statement is about the measure
  of the union itself, which is a finite union of closed sets and so measurable.
* `IsKakeya` places the segment symmetrically about its centre, `{x + t ω : -1/2 ≤ t ≤ 1/2}`,
  as the page does; translating a segment does not change which sets contain one in every
  direction, so this agrees with the usual `t ∈ [0, 1]` convention.
* The conclusion is in `ℝ≥0∞`, the codomain of `dimH`, and `(d + 1) / 2` is formed there.

## References

* J. Bourgain, *Besicovitch type maximal operators and applications to Fourier analysis*,
  Geometric and Functional Analysis 1(2) (1991), 147–187, doi:10.1007/bf01896376.
* T. Wolff, *An improved bound for Kakeya type maximal functions*, Revista Matemática
  Iberoamericana 11(3) (1995), 651–674, doi:10.4171/rmi/188.
-/

@[expose] public section

namespace MathlibExt.Analysis.BourgainBushKakeyaWanted

namespace BourgainBushKakeya

open MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- **A tube.** The cylinder of cross-sectional radius `δ` and length `1` about the segment
through `a` in the direction `ω`: the points whose component along `ω` lies within `1/2` of
that of `a` and whose component orthogonal to `ω` lies within `δ` of it.

Source: J. Bourgain, *Besicovitch type maximal operators and applications to Fourier
analysis*, Geom. Funct. Anal. 1(2) (1991), 147–187, §2, where the maximal operator averages
over tubes of radius `δ` and length `1`. -/
def tube (ω a : EuclideanSpace ℝ (Fin d)) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | |inner ℝ (x - a) ω| ≤ 1 / 2 ∧
    ‖(x - a) - (inner ℝ (x - a) ω : ℝ) • ω‖ ≤ δ}

/-- **A Kakeya set.** A subset of `ℝ^d` containing, for every unit direction `ω`, the unit
segment `{x + t ω : -1/2 ≤ t ≤ 1/2}` about some point `x`.

Source: J. Bourgain, *Besicovitch type maximal operators and applications to Fourier
analysis*, Geom. Funct. Anal. 1(2) (1991), 147–187, §1. -/
def IsKakeya (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ ω : EuclideanSpace ℝ (Fin d), ‖ω‖ = 1 →
    ∃ x : EuclideanSpace ℝ (Fin d),
      {y | ∃ t : ℝ, -(1 / 2) ≤ t ∧ t ≤ 1 / 2 ∧ y = x + t • ω} ⊆ K

/-- **Bourgain's bush bound for direction-separated tubes.** Let $d \ge 2$. There is a constant
$c_d > 0$, depending only on $d$, such that for every $\delta \in (0, 1/2]$ and every finite
family of tubes of cross-sectional radius $\delta$ and length $1$ in $\mathbb R^d$ whose unit
directions are $\delta$-separated, meaning $\|\omega_i - \omega_j\| \ge \delta$ for $i \ne j$,
the Lebesgue measure of the union of the family is at least
$c_d |\mathcal T|^{1/2} \delta^{d-1}$.

The bound is the geometric bush argument: at a point lying in many tubes, those tubes form a
bush whose separated directions make them nearly disjoint away from the point.

Source: J. Bourgain, *Besicovitch type maximal operators and applications to Fourier analysis*,
Geom. Funct. Anal. 1(2) (1991), 147–187, doi:10.1007/bf01896376, §2; see also T. Wolff, *An
improved bound for Kakeya type maximal functions*, Rev. Mat. Iberoam. 11(3) (1995), 651–674,
doi:10.4171/rmi/188, §1, for the bush argument and the exponent it gives. -/
public theorem_wanted bourgain_bush_tube_bound (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
        ∀ (ι : Type) [Fintype ι] (ω a : ι → EuclideanSpace ℝ (Fin d)),
          (∀ i, ‖ω i‖ = 1) → (∀ i j, i ≠ j → δ ≤ ‖ω i - ω j‖) →
            ENNReal.ofReal (c * Real.sqrt (Fintype.card ι) * δ ^ (d - 1)) ≤
              volume (⋃ i, tube (ω i) (a i) δ)

/-- **The Kakeya dimension lower bound from the bush argument.** Let $d \ge 2$. Every Kakeya
set $K \subseteq \mathbb R^d$, that is, every set containing a unit segment in every direction,
has Hausdorff dimension at least $(d+1)/2$.

No compactness or measurability of $K$ is assumed.

Source: J. Bourgain, *Besicovitch type maximal operators and applications to Fourier analysis*,
Geom. Funct. Anal. 1(2) (1991), 147–187, doi:10.1007/bf01896376, §1 and §2, where the bound
follows from the tube estimate above; see also T. Wolff, *An improved bound for Kakeya type
maximal functions*, Rev. Mat. Iberoam. 11(3) (1995), 651–674, doi:10.4171/rmi/188, §1, which
records this exponent before improving it. -/
public theorem_wanted kakeya_dimH_ge_half_dim_add_one (hd : 2 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsKakeya K) :
    ((d : ℝ≥0∞) + 1) / 2 ≤ dimH K

end BourgainBushKakeya

end MathlibExt.Analysis.BourgainBushKakeyaWanted

end
