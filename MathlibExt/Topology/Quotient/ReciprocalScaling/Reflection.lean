/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.ReciprocalScaling.Puncture
import Mathlib.Tactic

/-!
# The product coordinate and the Hausdorff reflection
-/

public noncomputable section
open Set Function Topology
namespace Topology.ReciprocalScaling
open scoped Topology.ReciprocalScaling

lemma nonzero_fiber {q : Orbit} (n : product q ≠ 0) : q = horizontal (product q) := by
  rcases labels_exhaust q with e|e|rfl
  · exact e
  · exact e.trans ((across _ _).mpr ⟨rfl,n⟩).symm
  · exact (n tip_read).elim

lemma zero_fiber (q : Orbit) : product q = 0 ↔ q = horizontal 0 ∨ q = vertical 0 ∨ q = tip := by
  constructor
  · intro h; simpa only [h] using labels_exhaust q
  · rintro (rfl|rfl|rfl); exacts [horizontal_read _,vertical_read _,tip_read]

lemma product_open : IsOpenQuotientMap product := by
  refine ⟨fun u => ⟨horizontal u,horizontal_read u⟩,product_continuous,?_⟩; intro U op
  have eq : product '' U = (horizontal ⁻¹' U) ∪ (vertical ⁻¹' U) := by
    ext u; constructor
    · rintro ⟨q,hq,rfl⟩; rcases labels_exhaust q with e|e|e
      · exact Or.inl (e ▸ hq : horizontal (product q) ∈ U)
      · exact Or.inr (e ▸ hq : vertical (product q) ∈ U)
      · subst q; rw [tip_read]; exact Or.inl (zero_forces op hq).1
    · rintro (h|h)
      exacts [⟨horizontal u,h,horizontal_read _⟩,⟨vertical u,h,vertical_read _⟩]
  rw [eq]; exact (op.preimage continuous_horizontal).union (op.preimage continuous_vertical)

lemma constant_on_fiber {Y : Type*} [TopologicalSpace Y] [T1Space Y] {f : Orbit → Y}
    (h : Continuous f) (q : Orbit) : f q = f (horizontal (product q)) := by
  by_cases n : product q = 0
  · rw [n]; rcases (zero_fiber q).mp n with rfl|rfl|rfl
    · rfl
    · exact (vertical_specializes.map h).eq.trans (horizontal_specializes.map h).eq.symm
    · exact (horizontal_specializes.map h).eq.symm
  · exact congrArg f (nonzero_fiber n)

/-- **The product coordinate already has the universal property for maps into T₁ spaces.**
Every continuous map from the full reciprocal orbit quotient to a T₁ space factors uniquely
and continuously through the real product coordinate. In particular all three product-zero
orbits have the same image. No Hausdorff hypothesis on the target is required.

Source: Derived here in connection with the line action posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.5x, printed p. 158.
-/
theorem factor_t1 {Y : Type*} [TopologicalSpace Y] [T1Space Y] (f : C(Orbit, Y)) :
    ∃! h : C(ℝ, Y), ∀ q, h (product q) = f q := by
  refine ⟨⟨fun u => f (horizontal u),f.continuous.comp continuous_horizontal⟩,
    fun q => (constant_on_fiber f.continuous q).symm,?_⟩
  intro h eq; ext u; change h u = f (horizontal u)
  simpa only [horizontal_read] using eq (horizontal u)

/-- **The Hausdorff reflection of the full reciprocal orbit space is the real product line.**
The canonical map into the Hausdorff quotient followed by this homeomorphism sends the orbit
of $(x,y)$ to $xy$. Its inverse can be represented by the orbit of $(1,u)$ at every product $u$.

Source: Derived here in connection with the line action posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.5x, printed p. 158.
-/
def reflection : T2Quotient Orbit ≃ₜ ℝ where
  toFun := T2Quotient.lift product_continuous
  invFun := T2Quotient.mk ∘ horizontal
  left_inv q := by
    obtain ⟨u,rfl⟩ := T2Quotient.surjective_mk _ q
    exact (constant_on_fiber (T2Quotient.continuous_mk _) u).symm
  right_inv := horizontal_read
  continuous_toFun := T2Quotient.continuous_lift _
  continuous_invFun := (T2Quotient.continuous_mk _).comp continuous_horizontal

lemma reflection_read (q : Orbit) : reflection (T2Quotient.mk q) = product q := by rfl
lemma reflection_inverse (u : ℝ) : reflection.symm u = T2Quotient.mk (horizontal u) := by rfl

end Topology.ReciprocalScaling
