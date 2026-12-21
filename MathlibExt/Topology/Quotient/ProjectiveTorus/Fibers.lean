/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.ProjectiveTorus.Faces
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Tactic

/-!
# Topological types of the orbit and its stabilizer
-/

public noncomputable section
open Set Function Convexity Projectivization
open scoped LinearAlgebra.Projectivization
namespace Topology.ProjectiveTorus

variable {ι : Type*} [Fintype ι]

/-- **Active indices.** The indices $i$ whose weight `weights p` is positive, that is, the
nonvanishing homogeneous coordinates of $p$. -/
@[expose]
def active (p : ℙ ℂ (ι → ℂ)) : Set ι := {i | 0 < (weights p).weights i}

/-- **A marked projective torus orbit has one circle coordinate per remaining active index.**
For a point of finite complex projective space choose one of its nonvanishing homogeneous
coordinates. Its actual orbit, with the subspace topology, is a product of circles indexed by
all other nonvanishing coordinates. The chart reads phases relative to the marked coordinate.

Source: Derived here for the orbit classification posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.8x, printed p. 158.
-/
def orbit_chart (p : ℙ ℂ (ι → ℂ)) (a : ι) (ha : a ∈ active p) :
    MulAction.orbit (ι → Circle) p ≃ₜ ((active p \ {a} : Set ι) → Circle) := by
  let t := weights p; let S := active p
  have fromOrbit (q : MulAction.orbit (ι → Circle) p) : weights q.val = t :=
    (orbit_test _ _).mpr q.property
  let create (g : (S \ {a} : Set ι) → Circle) : MulAction.orbit (ι → Circle) p :=
    ⟨assemble t (fill S a g),(orbit_test _ _).mp (section_read.2 ..)⟩
  refine {toFun := fun q j => relative a j.val q.val, invFun := create,
          left_inv := ?_,right_inv := ?_,continuous_toFun := ?_,continuous_invFun := ?_}
  · intro q; apply Subtype.ext; have e := fromOrbit q
    have hs : weights q.val ∈ stratum S := by rw [e]; exact fun _ => Iff.rfl
    change assemble t (fill S a (fun j => relative a j.val q.val)) = q.val
    rw [← e]; exact marked_rebuild S ha q.val hs
  · intro g; funext j; change relative a j.val (assemble t (fill S a g)) = g j
    rw [relative_read _ _ ha j.property.1,fill_kept,fill_anchor,div_one]
  · apply continuous_pi; intro j; apply continuous_iff_continuousAt.mpr; intro q
    apply (relative_continuousAt a j.val q.val ?_ ?_).comp continuous_subtype_val.continuousAt
    exacts [fromOrbit q ▸ ha,fromOrbit q ▸ j.property.1]
  · apply Continuous.subtype_mk
    exact continuous_assemble.comp (continuous_const.prodMk (continuous_fill S a))

private def patch (S : Set ι) (c : Circle) (g : (Sᶜ : Set ι) → Circle) (i : ι) : Circle := by
  classical
  exact if h : i ∈ S then c else g ⟨i,h⟩

/-- **A projective coordinate stabilizer is a torus on the zero indices plus one common circle.**
Mark any active coordinate of a complex projective point. Evaluating a stabilizing phase tuple
there and at every zero coordinate gives an isomorphism of topological groups onto the product
of one common circle and the independent circles on the zero coordinates.

Source: Computing the isotropy subgroups is posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.8x, printed p. 158.
The marked topological group isomorphism is derived here. -/
def stabilizer_chart (p : ℙ ℂ (ι → ℂ)) (a : ι) (ha : a ∈ active p) :
    ContinuousMulEquiv (MulAction.stabilizer (ι → Circle) p)
      (Circle × (((active p)ᶜ : Set ι) → Circle)) where
  toFun g := (g.val a,fun j => g.val j.val)
  invFun u := ⟨patch (active p) u.1 u.2,(isotropy p _).mpr ⟨u.1,fun i hi => by
    have mem : i ∈ active p := hi; simp [patch,mem]⟩⟩
  left_inv g := by
    apply Subtype.ext; funext i
    change patch (active p) (g.val a) (fun j => g.val j.val) i = g.val i
    by_cases pos : i ∈ active p
    · obtain ⟨c,h⟩ := (isotropy p g.val).mp g.property
      simpa [patch,pos] using (h a ha).trans (h i pos).symm
    · simp [patch,pos]
  right_inv u := by
    apply Prod.ext
    · change patch (active p) u.1 u.2 a = u.1; simp [patch,ha]
    · funext j; change patch (active p) u.1 u.2 j.val = u.2 j
      simp [patch,show j.val ∉ active p from j.property]
  map_mul' _ _ := rfl
  continuous_toFun := ((continuous_apply a).comp continuous_subtype_val).prodMk
    (continuous_pi fun j => (continuous_apply j.val).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk; apply continuous_pi; intro i; by_cases hi : i ∈ active p
    · simpa [patch,hi] using (continuous_fst (X := Circle) (Y := ((active p)ᶜ : Set ι) → Circle))
    · simp only [patch,dite_eq_right hi]
      exact (continuous_apply (⟨i,hi⟩ : ↥((active p)ᶜ : Set ι))).comp continuous_snd

end Topology.ProjectiveTorus
