/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.RectangleReflections.Orbits
public import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Distinguishing the four single torus fibers from the whole folded seam
-/

public noncomputable section
open Set Metric Complex Function Topology
namespace Topology.RectangleReflections

/-- The four points of the torus whose coordinates are both $\pm1$. -/
@[expose]
def corners : Set (Circle × Circle) := ({1,-1} : Set Circle) ×ˢ ({1,-1} : Set Circle)

private lemma real_sign (z : Circle) : z.val.im = 0 ↔ z ∈ ({1,-1} : Set Circle) := by
  rw [← self_inv, ← Circle.coe_inj, Circle.coe_inv, self_eq_inv₀]
  have nz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  change _ ↔ z = 1 ∨ z = -1
  simp only [← Circle.coe_inj, Circle.coe_neg, Circle.coe_one]; tauto

lemma corner_iff (p : Circle × Circle) : p ∈ corners ↔ p = (p.1⁻¹,p.2⁻¹) := by
  change _ ∧ _ ↔ _
  rw [← real_sign,← real_sign,← self_inv,← self_inv]; constructor
  · rintro ⟨a,b⟩; exact Prod.ext a b
  · intro e; exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

lemma fiber_pair (p : Circle × Circle) : marks ⁻¹' {marks p} = {p,(p.1⁻¹,p.2⁻¹)} := by
  ext q; change marks q = marks p ↔ _; rw [eq_comm,marks_eq]; rfl

/-- **The torus-to-pillowcase map has four singleton fibers and double fibers everywhere else.**
The only singleton fibers are at the four pairs of real circle signs $(\pm1,\pm1)$. At every
other ordered pair the fiber consists of that pair and its distinct simultaneous conjugate.

Source: Derived here for the orientation-preserving orbit space posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov, [*Elementary Topology: Problem
Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf), the
authors' undated copy (the copy prints no edition or year), §29, Problem 29.7x, printed p. 158. -/
theorem torus_fibers : corners.ncard = 4 ∧ ∀ p : Circle × Circle,
    (p ∈ corners → (marks ⁻¹' {marks p}).ncard = 1) ∧
    (p ∉ corners → (marks ⁻¹' {marks p}).ncard = 2) := by
  classical
  have ne : (1 : Circle) ≠ -1 := by
    intro h; have e := congrArg (fun w : Circle => w.val.re) h; norm_num at e
  refine ⟨by rw [corners,ncard_prod,ncard_pair ne],?_⟩
  intro p; rw [fiber_pair]; constructor <;> intro h
  · obtain e := (corner_iff p).mp h; rw [← e]; simp
  · exact ncard_pair (fun e => h ((corner_iff p).mpr e))

lemma four_values : (marks '' corners).ncard = 4 := by
  rw [Set.InjOn.ncard_image,torus_fibers.1]
  intro p hp q _ eq
  rcases (marks_eq p q).mp eq with e|e
  · exact e.symm
  · exact ((corner_iff p).mp hp).trans e.symm

lemma half_periods {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ × ℝ) :
    torus a b p ∈ corners ↔ ∃ k l : ℤ, p = (a*k,b*l) := by
  have axis {A : ℝ} (pos : 0 < A) (x : ℝ) :
      phase A x = (phase A x)⁻¹ ↔ ∃ k : ℤ, x = A*k := by
    rw [phase_reverse pos]; constructor
    · rintro ⟨i,h⟩; use -(index i); change -(x+2*A*(index i : ℝ)) = x at h
      push_cast; linarith
    · rintro ⟨k,rfl⟩; use index.symm (-k); simp [move]; ring
  rw [corner_iff,Prod.ext_iff]
  change (phase a p.1 = (phase a p.1)⁻¹ ∧ phase b p.2 = (phase b p.2)⁻¹) ↔ _
  rw [axis ha p.1,axis hb p.2]; constructor
  · rintro ⟨⟨k,h⟩,⟨l,e⟩⟩; exact ⟨k,l,Prod.ext h e⟩
  · rintro ⟨k,l,rfl⟩; exact ⟨⟨k,rfl⟩,⟨l,rfl⟩⟩

/-- The projection from `pillow` to `board`. -/
@[expose]
def forgetFace (q : pillow) : board := ⟨q.val.1,q.property.1⟩

lemma forget_read {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ × ℝ) :
    forgetFace (even_quotient ha hb (Quotient.mk _ p)) =
      chamber_chart ha hb (full_quotient ha hb (Quotient.mk _ p)) := by
  rw [even_read,full_read,Homeomorph.apply_symm_apply]; rfl

lemma sheet_pair (u : board) : forgetFace ⁻¹' {u} = {face true u,face false u} := by
  ext q; change forgetFace q = u ↔ q = face true u ∨ q = face false u; constructor
  · rintro rfl; exact face_cases q
  · rintro (rfl|rfl) <;> rfl

/-- **The pillowcase fold has singleton boundary fibers and double interior fibers.**
The natural map from the oriented orbit surface to the full reflection square has one point
above every boundary point and two points above each interior point. Its two preimages are
read directly from the positive and negative faces.

Source: Derived here for the two orbit spaces posed as exercises in O. Viro, O. Ivanov, N.
Netsvetaev and V. Kharlamov, [*Elementary Topology: Problem
Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf), the
authors' undated copy (the copy prints no edition or year), §29, Problems 29.6x and 29.7x,
printed p. 158. -/
theorem folded_fibers (u : board) : (forgetFace ⁻¹' {u}).ncard = if ‖u.val‖ = 1 then 1 else 2 := by
  classical
  rw [sheet_pair]; split_ifs with h
  · rw [((face_seam.2.2 u u).mpr ⟨rfl,h⟩)]; simp
  · exact ncard_pair (fun e => h (((face_seam.2.2 u u).mp e).2))

end Topology.RectangleReflections
