/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.StarCollapse.Fibers
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Properness and surjectivity of the radial maps
-/

public noncomputable section
open Set Metric NormedSpace Function
open scoped unitInterval
namespace Topology.StarCollapse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a : E} {A : Set E}

lemma onto (hA : IsCompact A) (ha : a ∈ A) (t : I) : Surjective (radial a A t) := by
  intro y; by_cases e : y = a
  · exact ⟨a, (radial_center ..).trans e.symm⟩
  let u := normalize (y - a)
  have hu : ‖u‖ = 1 := norm_normalize (sub_ne_zero.mpr e)
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall a).mp hA.isBounded
  have hR' : 0 ≤ R := by simpa using (hR ha : dist a a ≤ R)
  let L := dist y a + R
  let f (s : ℝ) := radius a A t (a + s • u)
  have cf : Continuous f := (radius_continuous a A).comp <|
    continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
  have hf : f 0 = 0 := by simp [f, radius, infDist_zero_of_mem ha]
  have hL : 0 ≤ L := add_nonneg dist_nonneg hR'
  have big := radial_loss hA ha hR (a + L • u)
  have d : dist (a + L • u) a = L := by simp [dist_eq_norm, norm_smul, hu, abs_of_nonneg hL]
  rw [d] at big
  have ge : dist y a ≤ f L := by
    have H := distance_le_radius ha t (a + L • u); dsimp [L] at big; dsimp [f]; linarith
  obtain ⟨s, hs, eq⟩ := intermediate_value_Icc hL cf.continuousOn
    (show dist y a ∈ Icc (f 0) (f L) from ⟨by rw [hf]; exact dist_nonneg, ge⟩)
  have hpos : 0 < s := lt_of_le_of_ne hs.1 fun H => by
    subst s; exact (dist_ne_zero.mpr e) (eq.symm.trans hf)
  refine ⟨a + s • u, ?_⟩; rw [along_ray hu hpos]; change a + f s • u = y
  rw [eq, dist_eq_norm]; simp [u]

lemma proper [ProperSpace E] (hA : IsCompact A) (ha : a ∈ A) (t : I) :
    IsProperMap (radial a A t) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨at_time ha t, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall a).mp hA.isBounded
  obtain ⟨S, hS⟩ := (isBounded_iff_subset_closedBall a).mp hK.isBounded
  apply (isCompact_closedBall a (S + R)).of_isClosed_subset (hK.isClosed.preimage (at_time ha t))
  intro x hx; have H : dist (radial a A t x) a ≤ S := hS hx
  rw [radial_dist ha] at H
  change dist x a ≤ S + R; linarith [radial_loss hA ha hR x, distance_le_radius ha t x]

/-- **The radial homotopy consists of proper quotient maps at every time.**
Let $A$ be compact and $a\in A$ in a proper real normed space. For every $0\le t\le1$, the
radial map centered at $a$, with radius $(1-t)\|x-a\|+t\,d(x,A)$, is proper and is a quotient
map onto the entire space. Star-shapedness is not needed for these two properties.

Source: Derived here for the planar collapses posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.5(1–5), printed p. 120. -/
theorem proper_quotient [ProperSpace E] (hA : IsCompact A) (ha : a ∈ A) (t : I) :
    IsProperMap (radial a A t) ∧ IsQuotientMap (radial a A t) :=
  ⟨proper hA ha t, (proper hA ha t).isClosedMap.isQuotientMap (at_time ha t) (onto hA ha t)⟩

end Topology.StarCollapse
