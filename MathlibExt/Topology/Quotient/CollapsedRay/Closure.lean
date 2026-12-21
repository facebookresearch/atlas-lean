/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.CollapsedRay.Escape
import Mathlib.Tactic

/-!
# Recovering the boundary class by sequences and transporting the model
-/

public noncomputable section
open Set Metric Filter Function Complex Topology
namespace Topology.CollapsedPlaneRay

local notation "Q" => Quotient (identify ray)

/-- **Closure at the collapsed ray is detected by a sequence converging to one boundary lift.**
For any subset of the plane-ray quotient, its closure contains the collapsed point exactly
when there is a sequence of half-plane representatives whose classes lie in the subset and
whose representatives converge to a single point of the real boundary.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §22, Problem 22.7, printed p. 120,
which asks about the homeomorphism type of the quotient. -/
theorem closure_tip (S : Set Q) : tip ∈ closure S ↔ ∃ x : ℝ, ∃ p : ℕ → half,
    (∀ n, point (p n) ∈ S) ∧ Tendsto p atTop (𝓝 (foot x)) := by
  have e := point_closed.closure_image_eq_of_continuous point_quotient.continuous (point ⁻¹' S)
  rw [image_preimage_eq _ point_quotient.surjective] at e; rw [e]
  constructor
  · rintro ⟨a,ha,k⟩; obtain ⟨p,hp,lim⟩ := mem_closure_iff_seq_limit.mp ha
    have eq : a = foot a.val.re := by
      apply Subtype.ext; apply Complex.ext; · rfl
      exact (point_eq_tip a).mp k
    exact ⟨_,p,hp,eq ▸ lim⟩
  · rintro ⟨x,p,hp,lim⟩; exact ⟨foot x, mem_closure_iff_seq_limit.mpr ⟨p,hp,lim⟩,
      (point_eq_tip _).mpr rfl⟩

lemma frechet : FrechetUrysohnSpace Q := by
  constructor; intro S q h
  have e := point_closed.closure_image_eq_of_continuous point_quotient.continuous (point ⁻¹' S)
  rw [image_preimage_eq _ point_quotient.surjective] at e; rw [e] at h
  obtain ⟨a,ha,rfl⟩ := h; obtain ⟨p,hp,lim⟩ := mem_closure_iff_seq_limit.mp ha
  exact ⟨point ∘ p,hp,point_quotient.continuous.continuousAt.tendsto.comp lim⟩

lemma transport {Y : Type*} [TopologicalSpace Y] (q : C(ℂ, Y)) (hq : IsQuotientMap q)
    (ker : ∀ x y, q x = q y ↔ x = y ∨ x ∈ ray ∧ y ∈ ray) :
    ∃ e : Q ≃ₜ Y, ∀ x : ℂ, e (Quotient.mk _ x) = q x := by
  refine ⟨(Homeomorph.Quotient.congrRight (r' := Setoid.ker q) (fun x y => (ker x y).symm)).trans
    hq.homeomorph, fun _ => rfl⟩

end Topology.CollapsedPlaneRay
