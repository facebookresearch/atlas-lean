/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Topology.Covering.Basic

@[expose] public section

namespace WantedExt.Biology.HopfListingSphereWanted

open Quaternion
open scoped Manifold ContDiff

/-- The primary gaze direction `i`. -/
def primary : ℍ := ⟨0, 1, 0, 0⟩

/-- Quaternion conjugation applied to the primary gaze direction. -/
noncomputable def hopf (a : ℍ) : ℍ := a * primary * star a

noncomputable def listingSphere : Set ℍ := {a | ‖a‖ = 1 ∧ a.imI = 0}

noncomputable def listingEquator : Set ℍ := {a | a ∈ listingSphere ∧ a.re = 0}

noncomputable def gazeSphere : Set ℍ := {x | ‖x‖ = 1 ∧ x.re = 0}

/-- Standard sphere coordinates, with the usual two-dimensional smooth structure. -/
noncomputable abbrev Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Coordinates in the orthonormal basis `1, j, k` of Listing's subspace. -/
noncomputable def listingPoint (a : Sphere) : ℍ := ⟨a.val 0, 0, a.val 1, a.val 2⟩

/-- Coordinates in the orthonormal basis `i, j, k` of the gaze subspace. -/
noncomputable def gazePoint (x : Sphere) : ℍ := ⟨0, x.val 0, x.val 1, x.val 2⟩

noncomputable def positiveHemisphere : TopologicalSpace.Opens Sphere :=
  ⟨{a | 0 < a.val 0}, isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_subtype_val)⟩

noncomputable def offEquator : TopologicalSpace.Opens Sphere :=
  ⟨{a | a.val 0 ≠ 0}, isOpen_ne_fun
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_subtype_val)
    continuous_const⟩

noncomputable def puncturedGazeSphere : TopologicalSpace.Opens Sphere :=
  ⟨{x | x.val 0 ≠ -1}, isOpen_ne_fun
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_subtype_val)
    continuous_const⟩

/-- Unit-circle coordinates in the meridian plane spanned by `1` and `p`. -/
noncomputable def listingMeridian (p : ℍ) (z : Circle) : ℍ :=
  ((z : ℂ).re : ℍ) + (z : ℂ).im • p

/-- Unit-circle coordinates in the gaze meridian plane spanned by `i` and `p * i`. -/
noncomputable def gazeMeridian (p : ℍ) (z : Circle) : ℍ :=
  (z : ℂ).re • primary + (z : ℂ).im • (p * primary)

noncomputable def positiveHalfMeridian : TopologicalSpace.Opens Circle :=
  ⟨{z | 0 < (z : ℂ).re}, isOpen_lt continuous_const
    (Complex.continuous_re.comp continuous_subtype_val)⟩

noncomputable def puncturedGazeMeridian : TopologicalSpace.Opens Circle :=
  ⟨{z | z ≠ -1}, isOpen_ne_fun continuous_id continuous_const⟩

noncomputable def greatCircle (p m : ℍ) (t : ℝ) : ℍ :=
  Real.cos t • p + Real.sin t • m

/-- Rotation through angle `θ` about a unit imaginary quaternion `v`. -/
noncomputable def axisRotation (v : ℍ) (θ : ℝ) (x : ℍ) : ℍ :=
  NormedSpace.exp ((θ / 2) • v) * x * star (NormedSpace.exp ((θ / 2) • v))

/-- **Restriction of the Hopf map to Listing's sphere, Theorem 1.**
The poles map to `i`, the equator collapses to `-i`, and away from that exceptional fiber
there is a two-sheeted covering with antipodal fibers. On each full meridian the arc-length
parameter doubles, with transverse direction `p * i`; the positive half-meridian maps
smoothly and invertibly to the gaze meridian minus `-i`. For the great circle through two
distinct positive-hemisphere points, `p` is an oriented equator point and `m` the positive
point of maximal latitude. Its canonical parametrization rotates `-i` about `m * star p`
through twice the parameter. The actual Hopf restriction is a smooth diffeomorphism from
the positive hemisphere onto the gaze sphere minus `-i`.

The orthonormality and plane-span hypotheses below specify the source's canonical geodesic
frame. The term “branched Z₂-covering” is expressed by the exceptional-fiber clauses together
with an ordinary covering on the complement of the equator; the collapsed equator itself
is not a discrete covering fiber. Sphere and meridian smooth structures are the standard
ones in their displayed orthonormal coordinates.

Source: D. Alekseevsky, “Microsaccades, Drifts, Hopf Bundle and Neurogeometry”,
Journal of Imaging 8 (2022), 76, Section 3.3, Lemmas 1–2, canonical geodesic parametrization
and Theorem 1, https://doi.org/10.3390/jimaging8030076. -/
public theorem_wanted hopf_restriction_listing_sphere :
    (Isometry listingPoint ∧ Set.range listingPoint = listingSphere ∧
      Isometry gazePoint ∧ Set.range gazePoint = gazeSphere ∧
      Set.range (fun a : positiveHemisphere => listingPoint a.val) =
        {a | a ∈ listingSphere ∧ 0 < a.re} ∧
      Set.range (fun a : offEquator => listingPoint a.val) =
        listingSphere \ listingEquator ∧
      Set.range (fun x : puncturedGazeSphere => gazePoint x.val) =
        gazeSphere \ {-primary}) ∧
    (hopf 1 = primary ∧ hopf (-1) = primary ∧
      hopf '' listingEquator = {-primary}) ∧
    (∃ f : offEquator → puncturedGazeSphere,
      IsCoveringMap f ∧ Function.Surjective f ∧
      (∀ a, gazePoint (f a).val = hopf (listingPoint a.val)) ∧
      (∀ a b, f a = f b ↔
        listingPoint b.val = listingPoint a.val ∨
        listingPoint b.val = -listingPoint a.val)) ∧
    (∀ p : ℍ, p ∈ listingEquator →
      Isometry (listingMeridian p) ∧ Isometry (gazeMeridian p) ∧
      (∀ t : ℝ,
        NormedSpace.exp (t • p) = (Real.cos t : ℍ) + Real.sin t • p ∧
        listingMeridian p (Circle.exp t) = NormedSpace.exp (t • p) ∧
        hopf (NormedSpace.exp (t • p)) = axisRotation p (2 * t) primary ∧
        hopf (listingMeridian p (Circle.exp t)) = gazeMeridian p (Circle.exp (2 * t)) ∧
        hopf (NormedSpace.exp (t • p)) =
          Real.cos (2 * t) • primary + Real.sin (2 * t) • (p * primary)) ∧
      (∃ f : Set.range (listingMeridian p) → Set.range (gazeMeridian p),
        IsCoveringMap f ∧ Function.Surjective f ∧
        (∀ a, (f a).val = hopf a.val) ∧
        (∀ a b, f a = f b ↔ b.val = a.val ∨ b.val = -a.val)) ∧
      (∃ d : positiveHalfMeridian ≃ₘ⟮𝓡 1, 𝓡 1⟯ puncturedGazeMeridian,
        (∀ z, (d z).val = z.val ^ 2) ∧
        (∀ z, gazeMeridian p (d z).val = hopf (listingMeridian p z.val)))) ∧
    (∀ x y p m : ℍ,
      x ∈ listingSphere → 0 < x.re →
      y ∈ listingSphere → 0 < y.re → x ≠ y →
      p ∈ listingEquator → m ∈ listingSphere → 0 < m.re →
      inner ℝ p m = 0 →
      Submodule.span ℝ ({x, y} : Set ℍ) = Submodule.span ℝ ({p, m} : Set ℍ) →
      let v := m * star p
      v ∈ gazeSphere ∧
      (∀ t : ℝ,
        greatCircle p m t ∈ listingSphere ∧
        (greatCircle p m t).re ≤ m.re ∧
        greatCircle p m t = NormedSpace.exp (t • v) * p ∧
        hopf (NormedSpace.exp (t • v) * p) = axisRotation v (2 * t) (-primary)) ∧
      hopf '' Set.range (greatCircle p m) =
        Set.range (fun θ : ℝ => axisRotation v θ (-primary))) ∧
    (∃ d : positiveHemisphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ puncturedGazeSphere,
      ∀ a, gazePoint (d a).val = hopf (listingPoint a.val))

end WantedExt.Biology.HopfListingSphereWanted
