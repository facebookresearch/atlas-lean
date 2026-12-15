/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import WantedExt.Geometry.KakeyaHigherDimensionalWanted

/-!
# Bourgain's bush argument and the Kakeya dimension lower bound

Bourgain's geometric bush argument bounds from below the volume of a union of
direction-separated `δ`-tubes in `ℝ^d`, and the same argument, in a form that keeps a fixed
fraction of each tube, shows that every Kakeya set in `ℝ^d` has Hausdorff dimension at least
`(d + 1) / 2`.

## Main definitions

* `tube`: the cylinder of cross-sectional radius `δ` and length `1` about a unit direction.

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
  of distinct indices, so the index counts tubes with their orientation: two indices give the
  same set when their directions are opposite and their centres agree, and each set arises
  from boundedly many indices, which does not affect the bound.
* The volume bound is compared in `ℝ≥0∞` through `ENNReal.ofReal`, and `√` is
  `Real.sqrt`, so no measurability of the union is assumed: the statement is about the measure
  of the union itself, which is a finite union of closed sets and so measurable.
* The Kakeya hypothesis is `MathlibExt.Geometry.KakeyaHigherDimensionalWanted.IsKakeya`, the
  existing definition, which asks for the segment `[a, a + ω]` rather than the page's segment
  `{x + t ω : -1/2 ≤ t ≤ 1/2}` centred at `x`: the two are the same segment, with
  `a = x - ω / 2`, so a set contains one for every direction exactly when it contains the
  other.
* The conclusion is in `ℝ≥0∞`, the codomain of `dimH`, and `(d + 1) / 2` is formed there.
* The bush argument behind the tube bound: at a point lying in many tubes, those tubes form a
  bush whose separated directions keep them nearly disjoint away from the point, so their
  union is large.
* The dimension bound is not a formal consequence of `bourgain_bush_tube_bound` as stated: a
  bound on the measure of a union of whole tubes gives lower Minkowski dimension, and the
  Hausdorff bound needs the bush argument in the form that keeps a fixed fraction of each
  tube, together with the passage from such a maximal estimate to Hausdorff dimension.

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

Source: T. Wolff, *An improved bound for Kakeya type maximal functions*, Rev. Mat. Iberoam.
11(3) (1995), 651–674, p. 651, which takes the cylinders of length 1 and cross-sectional
radius `δ` with axis in a given direction, following the notation of J. Bourgain,
*Besicovitch type maximal operators and applications to Fourier analysis*, Geom. Funct. Anal.
1(2) (1991), 147–187. -/
def tube (ω a : EuclideanSpace ℝ (Fin d)) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | |inner ℝ (x - a) ω| ≤ 1 / 2 ∧
    ‖(x - a) - (inner ℝ (x - a) ω : ℝ) • ω‖ ≤ δ}

/-- **Bourgain's bush bound for direction-separated tubes.** Let $d \ge 2$. There is a constant
$c_d > 0$, depending only on $d$, such that for every $\delta \in (0, 1/2]$ and every finite
family of tubes of cross-sectional radius $\delta$ and length $1$ in $\mathbb R^d$ whose unit
directions are $\delta$-separated, meaning $\|\omega_i - \omega_j\| \ge \delta$ for $i \ne j$,
the Lebesgue measure of the union of the family is at least
$c_d |\mathcal T|^{1/2} \delta^{d-1}$.

Source: J. Bourgain, *Besicovitch type maximal operators and applications to Fourier analysis*,
Geom. Funct. Anal. 1(2) (1991), 147–187, pp. 153–154, doi:10.1007/bf01896376, the pages at
which T. Wolff, *An improved bound for Kakeya type maximal functions*, Rev. Mat. Iberoam.
11(3) (1995), 651–674, doi:10.4171/rmi/188, locates this argument of Bourgain's; Wolff gives
his version of it as Lemma 2.1 in §2, p. 657, with its proof on pp. 657–658. Wolff's lemma is
stated for a set filling a fixed fraction of each tube, which is more than the union bound
here. -/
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

Neither compactness nor measurability of $K$ is assumed.

Source: J. Bourgain, *Besicovitch type maximal operators and applications to Fourier analysis*,
Geom. Funct. Anal. 1(2) (1991), 147–187, doi:10.1007/bf01896376, whose bush argument T. Wolff,
*An improved bound for Kakeya type maximal functions*, Rev. Mat. Iberoam. 11(3) (1995),
651–674, doi:10.4171/rmi/188, locates at pp. 153–154 of that paper; Wolff's §2 gives the
maximal estimate with this exponent as Proposition 2.1, p. 658, and his Remark on p. 658
records that this case follows from his Lemma 2.1. For $d \ge 3$ Wolff states the stronger
bound $(d+2)/2$, for any Besicovitch or Nikodym set in $\mathbb R^d$, as an immediate corollary
of his Theorem 1 (§1, p. 652), without defining a Besicovitch set there; the one definition he
gives, in Remark 3, p. 661, is of a compact set, for a bound on Minkowski dimension. Wolff does
not prove the passage from a maximal estimate to Hausdorff dimension; for it he refers to
Bourgain ("cf. [1]", §1, p. 652). -/
public theorem_wanted kakeya_dimH_ge_half_dim_add_one (hd : 2 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (hK : MathlibExt.Geometry.KakeyaHigherDimensionalWanted.IsKakeya K) :
    ((d : ℝ≥0∞) + 1) / 2 ≤ dimH K

end BourgainBushKakeya

end MathlibExt.Analysis.BourgainBushKakeyaWanted

end
