/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.PositiveAffineLine.Classification
import Mathlib.Tactic

/-!
# Which endomorphisms are automorphisms?
-/

public noncomputable section
open Function Topology Real
namespace Topology.PositiveAffineLine
open scoped Topology.PositiveAffineLine

lemma frame_comp (k d j c : ℝ) (g : Aff) :
    changeFrame k d (changeFrame j c g) = changeFrame (k*j) (k*c+d) g := by
  obtain ⟨b,t⟩ := g
  change changeFrame k d (changeFrame j c (pair b.toAdd t.toAdd)) =
    changeFrame (k*j) (k*c+d) (pair b.toAdd t.toAdd)
  rw [change_read,change_read,change_read,pair_inj]; exact ⟨by ring,rfl⟩

lemma frame_id (g : Aff) : changeFrame 1 0 g = g := by
  change pair (1*shift g+0*(1-exp (time g))) (time g) = g; simp [pair_eta]

/-- **`changeFrame k d` for a unit `k`, as a topological group automorphism**, with inverse
`changeFrame k⁻¹ (-(k⁻¹ d))`. -/
@[expose]
def frame (k : ℝˣ) (d : ℝ) : Aff ≃ₜ* Aff where
  toFun := changeFrame k d
  invFun := changeFrame (↑k⁻¹ : ℝ) (-((↑k⁻¹ : ℝ)*d))
  left_inv g := by rw [frame_comp]; simp [frame_id]
  right_inv g := by rw [frame_comp]; simp [mul_neg,frame_id]
  map_mul' := (changeFrame k d).map_mul
  continuous_toFun := (changeFrame k d).continuous
  continuous_invFun := (changeFrame ..).continuous

lemma frame_read (k : ℝˣ) (d : ℝ) (g : Aff) : frame k d g = changeFrame k d g := rfl

lemma weight_of_injective (f : Endo) (h : Injective f) : weight f ≠ 0 := by
  intro z; have e : f (tr 1) = f (tr 0) := by rw [translation_read,translation_read,z]; simp
  exact one_ne_zero (pair_inj.mp (h e)).1

lemma weight_nonzero_form (f : Endo) (h : weight f ≠ 0) :
    ∃! p : ℝˣ × ℝ, changeFrame p.1 p.2 = f := by
  have ⟨p,e,_⟩ := forms_exhaust f
  rcases p with ⟨k,d⟩|⟨r,d⟩|c
  · refine ⟨(k,d),e,?_⟩; rintro ⟨j,b⟩ kf
    have inj : Injective model := fun _ _ eq => normal_forms.injective (by
      simpa only [normal_forms_apply] using eq)
    exact Sum.inl.inj (inj (show model (.inl (j,b)) = model (.inl (k,d)) from kf.trans e.symm))
  · exfalso; apply h; rw [← e]; change d*(1-exp (r.val*0)) = 0; simp
  · exfalso; apply h; rw [← e]; change c*0 = 0; simp

/-- **A continuous positive affine endomorphism is invertible precisely when translations survive.**
If the image of unit translation has nonzero translation weight, the endomorphism is a
continuous group isomorphism with continuous inverse. Conversely every such isomorphism has
nonzero translation weight; preserving log-slope alone is insufficient.

Source: Derived here for the example requested in the problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §27, Problem 27.8x, printed p. 147.
-/
theorem automorphism_iff (f : Endo) :
    (∃ e : Aff ≃ₜ* Aff, ∀ g, e g = f g) ↔ weight f ≠ 0 := by
  constructor
  · rintro ⟨e,h⟩; exact weight_of_injective f ((funext h) ▸ e.injective)
  · intro h; obtain ⟨⟨k,d⟩,e,_⟩ := weight_nonzero_form f h
    exact ⟨frame k d,fun g => (frame_read ..).trans (DFunLike.congr_fun e g)⟩

/-- **Every continuous automorphism of the positive affine group has a unique affine frame.**
There is exactly one pair $(k,d)$, with $k$ a nonzero real and $d$ real, for which the
automorphism on translation/log-slope coordinates is $(b,t)\mapsto(kb+d(1-e^t),t)$.

Source: Derived here for the example requested in the problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §27, Problem 27.8x, printed p. 147.
-/
theorem unique_frame (e : Aff ≃ₜ* Aff) : ∃! p : ℝˣ × ℝ, frame p.1 p.2 = e := by
  let f : Endo := ContinuousMonoidHom.toContinuousMonoidHom e
  obtain ⟨p,h,k⟩ := weight_nonzero_form f (weight_of_injective f e.injective)
  refine ⟨p,?_,?_⟩
  · apply DFunLike.ext; intro g; rw [frame_read]; exact DFunLike.congr_fun h g
  · intro q eq; apply k; apply DFunLike.ext; intro g
    exact (frame_read ..).symm.trans (DFunLike.congr_fun eq g)

lemma unique_conjugator (e : Aff ≃ₜ* Aff) : ∃! a : ℝ ≃ᵃ[ℝ] ℝ,
    ∀ g, realize (e g)*a = a*realize g := by
  obtain ⟨p,ep,hp⟩ := unique_frame e
  refine ⟨lineMap p.1 p.2,fun g => ?_,?_⟩
  · rw [← ep,frame_read]; exact intertwines ..
  · intro a ha
    have nz : a.linear 1 ≠ 0 := fun h =>
      one_ne_zero (a.linear.injective (h.trans a.linear.map_zero.symm))
    let k := Units.mk0 (a.linear 1) nz
    have ar : a = lineMap k (a 0) := by ext x; rw [affine_read a x,lineMap_apply]; rfl
    have eq : frame k (a 0) = e := by
      apply DFunLike.ext; intro g; apply positive_image.1
      apply mul_right_cancel (b := lineMap k (a 0))
      rw [frame_read,intertwines,← ar]; exact (ha g).symm
    have z := hp (k,a 0) eq
    exact ar.trans (congrArg (fun q : ℝˣ × ℝ => lineMap q.1 q.2) z)

end Topology.PositiveAffineLine
