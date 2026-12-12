/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.PowerSeries.LagrangeSolutionCoefficients
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Level-two network enumeration by decorated root generators

We use the root decomposition of Bouvel, Gambette and Mansouri, §7.1, Fig. 4. Subdivision of
an arc contributes an ordered sequence of attached subnetworks. Put `u = 1/(1-t)` for an
arbitrary sequence and `v = u-1` for a nonempty one. A symmetric pair that cannot be empty
on both sides contributes `(u²-1)/2`; if exactly one side is occupied it contributes `v`.

The two one-outlet generators (2a,b) are not galled: a path into the second reticulation
passes through the first on one of its sides. For 2a, tree-child requires one specified side
and one of a pair to be occupied. Outer planarity requires the chord of its theta graph to
be unsubdivided. For 2b, tree-child requires the side below the upper reticulation to be
occupied; outer planarity allows exactly one of the parallel sides to be occupied.

Both two-outlet generators (2c,d) are galled. In 2c, tree-child requires at least one of the
two sides out of the lower tree vertex to be occupied; outer planarity forces the chord
joining the two tree vertices to be unsubdivided. In 2d, tree-child imposes a nonempty pair
at each tree vertex. This generator already contains a subdivision of `K₂,₃`, so it never
occurs in the outer-planar class. Without tree-child the empty decoration has a horizontal
symmetry; its extra weight explains the `+1` in `(u⁶+1)/4`.

Liu, Lu, Wu and Yu, arXiv:2601.21578v1, Lemma 3.1, print the unrestricted tree-child
equation. The other restricted kernels below are derived from these side restrictions,
not transcribed from their table of asymptotic constants. We distinguish coefficients of
these series from an independently defined cardinality of directed graphs.
-/

@[expose] public section

namespace Phylogenetics.LevelTwo

open PowerSeries

/-- The structural restriction on every blob: none, tree-child, galled, or both. The
outer-planarity restriction is specified separately.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §1 and Theorem 2.1. -/
inductive Family where
  | general | treeChild | galled | galledTreeChild
  deriving DecidableEq, Repr

/-- Let `A` be a commutative `ℚ`-algebra, with subnetwork weight `t` and side-sequence
weight `u` in `A`. For an outer-planarity flag `outer` and a structural class `f`, sum the
non-leaf contributions: the binary split, level-one cycle, and permitted decorations of the
four level-two root generators. In the EGF `u=(1-t)⁻¹`.
Sources: Bouvel, Gambette and Mansouri, arXiv:1909.10460v3, §7.1, Fig. 4; Liu, Lu, Wu and
Yu, arXiv:2601.21578v1, Lemma 3.1, Fig. 2. Other restricted cases derived here. -/
def rootWeight {A : Type*} [CommRing A] [Algebra ℚ A] (outer : Bool) (f : Family) (t u : A) : A :=
  let half := algebraMap ℚ A (1 / 2)
  let quarter := algebraMap ℚ A (1 / 4)
  let v := u - 1
  let pair := u ^ 2 - 1
  let tc := f == .treeChild || f == .galledTreeChild
  let galled := f == .galled || f == .galledTreeChild
  let a := if tc then u ^ 2 * v * (if outer then v else pair)
    else if outer then u ^ 4 - 1 else u ^ 5 - 1
  let b := (if tc then u ^ 2 * v else u ^ 3) * (if outer then v else half * pair)
  let c := if tc then (if outer then u ^ 3 else u ^ 4) * pair
    else if outer then u ^ 5 else u ^ 6
  let d := if outer then 0 else quarter * (if tc then u ^ 2 * pair ^ 2 else u ^ 6 + 1)
  half * t ^ 2 + half * pair * t + (if galled then 0 else t * (a + b)) + t ^ 2 * (c + d)

/-- For each outer-planarity flag and structural class, the coefficients in ascending order
of `Q(t)` in the inverse equation `x=t(1-tQ(t))/(1-t)⁶`.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §3 (tree-child); other entries derived
from Bouvel, Gambette and Mansouri, arXiv:1909.10460v3, Fig. 4 and the side restrictions. -/
def feedback (outer : Bool) (f : Family) : List ℚ :=
  let a : List ℚ := match outer, f with
    | false, .general => [60, -162, 239, -208, 105, -28, 3]
    | false, .treeChild => [30, -70, 124, -126, 67, -18, 2]
    | false, .galled => [36, -96, 157, -148, 81, -24, 3]
    | false, .galledTreeChild => [30, -82, 142, -132, 67, -18, 2]
    | true, .general => [54, -158, 226, -188, 90, -22, 2]
    | true, .treeChild => [30, -74, 114, -116, 66, -18, 2]
    | true, .galled => [34, -94, 142, -128, 66, -18, 2]
    | true, .galledTreeChild => [30, -82, 130, -124, 66, -18, 2]
  a.map (· / 4)

/-- Coefficients, in ascending degree, of the common numerator `(1-X)⁶`.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §3; binomial expansion. -/
def topCoeffs : List ℚ := [1, -6, 15, -20, 15, -6, 1]

private theorem topPoly : Polynomial.ofCoeffList topCoeffs = (1 - Polynomial.X) ^ 6 := by
  norm_num [topCoeffs, Polynomial.ofCoeffList_cons, Polynomial.ofCoeffList_nil,
    Polynomial.C_ofNat]
  ring

/-- For a planarity flag and structural class, the coefficients of the rational kernel
`(1-X)⁶/(1-XQ(X))`, computed from the feedback polynomial.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §3; restricted cases derived here. -/
def kernelCoeff (outer : Bool) (f : Family) : ℕ → ℚ :=
  feedbackCoeff (topCoeffs.getD · 0) ((feedback outer f).getD · 0)

/-- For any structural class and planarity flag, the kernel has nonzero constant coefficient.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §3; normalization derived here. -/
theorem kernel_unit (outer : Bool) (f : Family) :
    constantCoeff (mk (kernelCoeff outer f)) ≠ 0 := by
  simp [kernelCoeff, feedbackCoeff, topCoeffs, constantCoeff_mk]

/-- The formal series for the decorated root specification in structural class `f`, with
or without the outer-planarity restriction: the inverse under composition of
`t(1-tQ(t))/(1-t)⁶`, with `Q` as in `feedback`. It has zero constant term.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §3; Bouvel, Gambette and Mansouri,
arXiv:1909.10460v3, §7.1. Restricted kernels other than tree-child are derived here. -/
noncomputable def egf (outer : Bool) (f : Family) : PowerSeries ℚ :=
  lagrangeSolution (mk (kernelCoeff outer f)) (kernel_unit outer f)

private theorem mk_list (l : List ℚ) :
    mk (l.getD · 0) = (Polynomial.ofCoeffList l : PowerSeries ℚ) := by
  ext n
  simp [Polynomial.coeff_coe, Polynomial.coeff_ofCoeffList]

/-- For every outer-planarity flag and structural class, the decorated-root series `t` is
algebraic: `t(1-tQ(t))=X(1-t)⁶`, where `Q` is the corresponding feedback polynomial.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §3; Bouvel, Gambette and Mansouri,
arXiv:1909.10460v3, §7.1. Restricted polynomial forms derived here. -/
theorem egf_algebraic (outer : Bool) (f : Family) :
    let t := egf outer f
    t * (1 - t * Polynomial.aeval t (Polynomial.ofCoeffList (feedback outer f))) =
      X * (1 - t) ^ 6 := by
  let t := egf outer f
  let k := mk (kernelCoeff outer f)
  obtain ⟨h0, ht⟩ := lagrangeSolution_spec k (kernel_unit outer f)
  change t = X * subst t k at ht
  have hs : HasSubst t := HasSubst.of_constantCoeff_zero' h0
  have hk : k = mk (topCoeffs.getD · 0) + X * (k * mk ((feedback outer f).getD · 0)) :=
    feedbackCoeff_series _ _
  rw [mk_list, topPoly, mk_list] at hk
  have hh := congrArg (substAlgHom hs) hk
  simp only [map_add, map_mul, substAlgHom_X, substAlgHom_coe, map_pow, map_sub, map_one,
    Polynomial.aeval_X, coe_substAlgHom] at hh
  change t * (1 - t * _) = _
  calc
    _ = (X * subst t k) *
        (1 - t * Polynomial.aeval t (Polynomial.ofCoeffList (feedback outer f))) :=
      congrArg (· * _) ht
    _ = _ := by linear_combination X * hh

/-- For any field containing the rationals and `t ≠ 1`, the non-leaf generator weights
in each of the eight cases give the inverse curve `t-rootWeight(t,1/(1-t))` equal to
`t(1-tQ(t))/(1-t)⁶`. No convergence hypothesis is needed for this rational identity.
Sources: Bouvel, Gambette and Mansouri, arXiv:1909.10460v3, §7.1; Liu, Lu, Wu and Yu,
arXiv:2601.21578v1, Lemma 3.1. The elimination is derived here. -/
theorem rootWeight_inverse {K : Type*} [Field K] [CharZero K] (outer : Bool) (f : Family)
    (t : K) (ht : t ≠ 1) :
    (t - rootWeight outer f t (1 - t)⁻¹) * (1 - t) ^ 6 =
      t * (1 - t * Polynomial.aeval t (Polynomial.ofCoeffList (feedback outer f))) := by
  have h : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  cases outer <;> cases f <;>
    norm_num [rootWeight, feedback, Polynomial.ofCoeffList_cons, Polynomial.ofCoeffList_nil] <;>
    field_simp [h] <;> ring

private theorem map_rootWeight {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A]
    [Algebra ℚ B] (φ : A →ₐ[ℚ] B) (outer : Bool) (f : Family) (t u : A) :
    φ (rootWeight outer f t u) = rootWeight outer f (φ t) (φ u) := by
  cases outer <;> cases f <;> simp [rootWeight]

/-- For every structural class and planarity flag, the decorated-root exponential generating
series `T` satisfies `T=X+rootWeight(T,(1-T)⁻¹)` in `ℚ⟦X⟧`. This is an untruncated identity;
the inverse of `1-T` exists since its constant coefficient is one.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, Lemma 3.1 and Fig. 2; Bouvel, Gambette
and Mansouri, arXiv:1909.10460v3, §7.1, Fig. 4; the other restricted equations derived here. -/
theorem egf_rootWeight (outer : Bool) (f : Family) :
    egf outer f = X + rootWeight outer f (egf outer f) (1 - egf outer f)⁻¹ := by
  let A := PowerSeries ℚ
  let F := FractionRing A
  have : CharZero F := algebraRat.charZero F
  let _ : Algebra ℚ F := DivisionRing.toRatAlgebra
  let t := egf outer f
  let φ : A →ₐ[ℚ] F := { algebraMap A F with commutes' := RingHom.map_rat_algebraMap _ }
  have hi : Function.Injective φ := IsFractionRing.injective A F
  have h0 : constantCoeff t = 0 := (lagrangeSolution_spec _ _).1
  have h1 : constantCoeff (1 - t) ≠ 0 := by simp [h0]
  have ht : φ t ≠ 1 := by
    intro he
    have h' := hi (he.trans φ.map_one.symm)
    simpa [h0] using congrArg constantCoeff h'
  have hn : 1 - φ t ≠ 0 := sub_ne_zero.mpr ht.symm
  have hu : φ (1 - t)⁻¹ = (1 - φ t)⁻¹ := by
    rw [← one_div, eq_div_iff hn]
    calc
      _ = φ ((1 - t)⁻¹ * (1 - t)) := by simp
      _ = 1 := by rw [PowerSeries.inv_mul_cancel _ h1, map_one]
  have hA := congrArg φ (egf_algebraic outer f)
  change φ (t * (1 - t * Polynomial.aeval t _)) = φ (X * (1 - t) ^ 6) at hA
  simp only [map_mul, map_sub, map_one, map_pow, ← Polynomial.aeval_algHom_apply] at hA
  have hR := rootWeight_inverse outer f (φ t) ht
  apply hi
  change φ t = φ (X + rootWeight outer f t (1 - t)⁻¹)
  rw [map_add, map_rootWeight, hu]
  exact sub_eq_iff_eq_add.mp (mul_right_cancel₀ (pow_ne_zero 6 hn) (hR.trans hA))

/-- For each outer-planarity flag and structural class, extract the labelled coefficient at
positive size `n+1` as `n!` times coefficient `n` in the `(n+1)`-st power of the rational
kernel `(1-t)⁶/(1-tQ(t))`. The algorithm uses only rational arithmetic and finite sums.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, Theorem 3.2; labelled form derived here. -/
def labelledCoeff (outer : Bool) (f : Family) (n : ℕ) : ℚ :=
  n.factorial * convolutionPowerCoeff (kernelCoeff outer f) (n + 1) n

/-- For every structural class, planarity flag and `n ≥ 0`, the executable coefficient
is `(n+1)!` times the actual degree-`n+1` coefficient of the decorated-root EGF.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §3, coefficient extraction by inversion. -/
theorem labelledCoeff_eq (outer : Bool) (f : Family) (n : ℕ) :
    labelledCoeff outer f n = ((n + 1).factorial : ℚ) * coeff (n + 1) (egf outer f) := by
  rw [egf, factorial_coeff_lagrangeSolution, coeff_pow_mk_eq_convolutionPowerCoeff]
  rfl

/-- For each planarity regime and structural class, the first five labelled coefficients of
the root-generator EGF, in order of leaf sizes one through five, are:

* Unrestricted general: `[1, 18, 1143, 120078, 17643570]`.
* Unrestricted tree-child: `[1, 3, 66, 2235, 99990]`.
* Unrestricted galled: `[1, 6, 162, 7158, 439080]`.
* Unrestricted galled tree-child: `[1, 3, 48, 1371, 53100]`.
* Outer-planar general: `[1, 15, 798, 70203, 8637690]`.
* Outer-planar tree-child: `[1, 3, 60, 1851, 76800]`.
* Outer-planar galled: `[1, 5, 114, 4233, 218310]`.
* Outer-planar galled tree-child: `[1, 3, 48, 1299, 47940]`.

The unrestricted tree-child fifth coefficient is `5! (3333/4) = 99990`.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, pp. 4–5 (tree-child EGF coefficients);
Bouvel, Gambette and Mansouri, arXiv:1909.10460v3, §7.1. Other values derived here. -/
theorem first_five (outer : Bool) (f : Family) :
    (List.range 5).map (labelledCoeff outer f) = match outer, f with
      | false, .general => [1, 18, 1143, 120078, 17643570]
      | false, .treeChild => [1, 3, 66, 2235, 99990]
      | false, .galled => [1, 6, 162, 7158, 439080]
      | false, .galledTreeChild => [1, 3, 48, 1371, 53100]
      | true, .general => [1, 15, 798, 70203, 8637690]
      | true, .treeChild => [1, 3, 60, 1851, 76800]
      | true, .galled => [1, 5, 114, 4233, 218310]
      | true, .galledTreeChild => [1, 3, 48, 1299, 47940] := by
  cases outer <;> cases f <;> decide +kernel

end Phylogenetics.LevelTwo
