/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
The related-index null-homotopy proof adapts the native construction in
Mathlib/Algebra/Homology/HomotopyCofiber.lean.
Copyright (c) 2023 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.Basic

/-!
# The universal map with zero unpaired source terms

The target inclusion composed with the source arrow is null homotopic
when the source term vanishes at every index without a predecessor.
This condition is automatic on predecessor-complete shapes, but is
required at the initial boundary of a nonnegative cochain shape.

Under that condition, the native cofiber descendant gives the universal
map equivalence with target maps and specified null homotopies. This is
a condition on the source complex, not a restriction on the strict
arrow functor: strict block maps exist for all shapes and all arrows.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G : HomologicalComplex C c} (φ : F ⟶ G) [HasHomotopyCofiber φ]

/-- Source terms at indices without an incoming relation are zero. -/
def ZeroUnpairedSource (F : HomologicalComplex C c) : Prop :=
  ∀ j, (¬ ∃ i, c.Rel i j) → IsZero (F.X j)

/-- Predecessor-complete shapes have no unpaired source terms. -/
theorem zeroUnpairedSource_of_predecessors (hc : ∀ j, ∃ i, c.Rel i j) :
    ZeroUnpairedSource F := fun j hj => False.elim (hj (hc j))

/-- The canonical target-inclusion null homotopy, requiring zero source
terms only at the unpaired incoming boundary. -/
def inrCompHomotopyOfZeroUnpaired (hF : ZeroUnpairedSource F) :
    Homotopy (φ ≫ inr φ) 0 where
  hom i j := if hij : c.Rel j i then inlX φ i j hij else 0
  zero i j hij := dif_neg hij
  comm j := by
    by_cases hj : ∃ i, c.Rel i j
    · obtain ⟨i, hij⟩ := hj
      rw [HomologicalComplex.prevD_eq _ hij, dif_pos hij]
      by_cases hnext : c.Rel j (c.next j)
      · simp only [HomologicalComplex.comp_f, homotopyCofiber_d,
          HomologicalComplex.zero_f, add_zero,
          inlX_d φ i j (c.next j) hij hnext,
          HomologicalComplex.dNext_eq _ hnext, dif_pos hnext,
          add_neg_cancel_left, inr_f]
      · rw [HomologicalComplex.dNext_eq_zero _ j hnext, zero_add,
          HomologicalComplex.zero_f, add_zero, homotopyCofiber_d,
          inlX_d' φ i j hij hnext, HomologicalComplex.comp_f, inr_f]
    · exact (hF j hj).eq_of_src _ _

@[simp]
theorem inrCompHomotopyOfZeroUnpaired_hom (hF : ZeroUnpairedSource F)
    (i j : ι) (hji : c.Rel j i) :
    (inrCompHomotopyOfZeroUnpaired φ hF).hom i j = inlX φ i j hji := by
  simp only [inrCompHomotopyOfZeroUnpaired, dif_pos hji]

/-- The supported null homotopy agrees with the established native one
on a predecessor-complete shape. -/
theorem inrCompHomotopyOfZeroUnpaired_eq_inrCompHomotopy
    (hc : ∀ j, ∃ i, c.Rel i j) :
    inrCompHomotopyOfZeroUnpaired φ (zeroUnpairedSource_of_predecessors hc) =
      inrCompHomotopy φ hc := by
  ext i j
  by_cases hij : c.Rel j i
  · simp [hij, inrCompHomotopy_hom]
  · simp only [Homotopy.zero _ _ _ hij]

/-- The native universal-map equivalence extends from a global
predecessor assumption to zero unpaired terms of the actual source. -/
def descEquivOfZeroUnpaired (hF : ZeroUnpairedSource F) (K : HomologicalComplex C c) :
    (Σ (α : G ⟶ K), Homotopy (φ ≫ α) 0) ≃ (homotopyCofiber φ ⟶ K) where
  toFun s := desc φ s.1 s.2
  invFun f :=
    ⟨inr φ ≫ f, (Homotopy.ofEq (by simp)).trans
      (((inrCompHomotopyOfZeroUnpaired φ hF).compRight f).trans
        (Homotopy.ofEq (by simp)))⟩
  right_inv f := by
    ext j
    by_cases hj : c.Rel j (c.next j)
    · apply ext_from_X φ (c.next j) j hj
      · simp [inrCompHomotopyOfZeroUnpaired_hom, Homotopy.trans, Homotopy.ofEq]
      · simp
    · apply ext_from_X' φ j hj
      simp
  left_inv s := by
    rw [descSigma_ext_iff]
    constructor
    · simp
    · intro i j hij
      simp [inrCompHomotopyOfZeroUnpaired_hom, Homotopy.trans, Homotopy.ofEq]

/-- The extension has precisely the native descendant as its forward map. -/
@[simp]
theorem descEquivOfZeroUnpaired_apply (hF : ZeroUnpairedSource F)
    (K : HomologicalComplex C c) (α : G ⟶ K) (H : Homotopy (φ ≫ α) 0) :
    descEquivOfZeroUnpaired φ hF K ⟨α, H⟩ = desc φ α H := rfl

/-- On predecessor-complete shapes, the equivalence is the existing native
universal-map equivalence. -/
theorem descEquivOfZeroUnpaired_eq_descEquiv
    (hc : ∀ j, ∃ i, c.Rel i j) (K : HomologicalComplex C c) :
    descEquivOfZeroUnpaired φ (zeroUnpairedSource_of_predecessors hc) K =
      descEquiv φ K hc := by
  apply Equiv.ext
  rintro ⟨α, H⟩
  rfl

end HomologicalComplex.homotopyCofiber
