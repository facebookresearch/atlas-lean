/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FunctorFamily.ArrowFailureSourceReindexing

/-!
# Uniform failure bounds from finite object representatives

Let \(\Phi_n:C\to\operatorname{Arr}(D)\) be arrow diagrams and \(P\) a
morphism property invariant under arrow isomorphisms. Suppose a finite list
of objects represents every object of \(C\) up to isomorphism. Individual
eventual property bounds on these representatives give a uniform bound:
take the finite maximum and transport each property along its representative
isomorphism using the actual diagram functor.

The construction permits repeated representatives and an empty list. In the
empty-list case the covering hypothesis forces an empty source category.
The bound is given explicitly by a foldr maximum with initial value zero.

Source: derived here.
-/

@[expose] public noncomputable section

universe uC vC uD vD

namespace CategoryTheory.FunctorFamily.ArrowFailure

variable {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]

private theorem le_foldr_max (d : C → ℕ) :
    ∀ xs : List C, ∀ X : C, X ∈ xs →
      d X ≤ xs.foldr (fun Y n => max (d Y) n) 0 := by
  intro xs
  induction xs with
  | nil =>
    intro X hX
    cases hX
  | cons Y ys ih =>
    intro X hX
    change d X ≤ max (d Y) (ys.foldr (fun Z n => max (d Z) n) 0)
    simp only [List.mem_cons] at hX
    rcases hX with rfl | hX
    · exact le_max_left _ _
    · exact le_trans (ih X hX) (le_max_right _ _)

/-- **An explicit finite maximum gives a uniform bound.** Let \(C,D\) be
categories, \(\Phi_n:C\to\operatorname{Arr}(D)\) arrow diagrams, and \(P\)
invariant under arrow isomorphisms. Let a finite list \(S\) represent every
object of \(C\) up to isomorphism. If a bound \(d_Y\) is supplied for each
representative \(Y\in S\), then \(\max(0,\{d_Y\mid Y\in S\})\) is a uniform
bound. The maximum is the explicit foldr computation over the given list.

Source: derived here. -/
theorem holdsAbove_foldr_max_of_representative_bounds
    (P : MorphismProperty D) [P.RespectsIso] (Φ : ℕ → (C ⥤ Arrow D))
    (xs : List C) (d : C → ℕ)
    (hcover : ∀ X : C, ∃ Y : C, Y ∈ xs ∧ Nonempty (Y ≅ X))
    (hbound : ∀ Y : C, Y ∈ xs → ∀ n : ℕ, d Y < n → P ((Φ n).obj Y).hom) :
    HoldsAbove P Φ (xs.foldr (fun Y n => max (d Y) n) 0) := by
  intro n hn X
  obtain ⟨Y, hY, ⟨e⟩⟩ := hcover X
  have hdY : d Y ≤ xs.foldr (fun Z k => max (d Z) k) 0 := le_foldr_max d xs Y hY
  have hP : P ((Φ n).obj Y).hom := hbound Y hY n (lt_of_le_of_lt hdY hn)
  exact (P.arrow_iso_iff ((Φ n).mapIso e)).mp hP

/-- **Pointwise eventual properties become uniform on finite isomorphism classes.**
Let \(C,D\) be categories, \(\Phi_n:C\to\operatorname{Arr}(D)\) arrow diagrams,
and \(P\) invariant under arrow isomorphisms. Suppose a finite list represents
every object of \(C\) up to isomorphism and every object individually has an
eventual \(P\)-bound. A uniform bound exists, obtained as the finite maximum
of chosen individual bounds on the representatives.

Source: derived here. -/
theorem exists_holdsAbove_of_pointwise_eventual
    (P : MorphismProperty D) [P.RespectsIso] (Φ : ℕ → (C ⥤ Arrow D))
    (xs : List C)
    (hcover : ∀ X : C, ∃ Y : C, Y ∈ xs ∧ Nonempty (Y ≅ X))
    (hpoint : ∀ X : C, ∃ d : ℕ, ∀ n : ℕ, d < n → P ((Φ n).obj X).hom) :
    ∃ d : ℕ, HoldsAbove P Φ d := by
  classical
  let d : C → ℕ := fun X => Classical.choose (hpoint X)
  refine ⟨xs.foldr (fun Y n => max (d Y) n) 0, ?_⟩
  apply holdsAbove_foldr_max_of_representative_bounds P Φ xs d hcover
  intro Y _ n hn
  exact (Classical.choose_spec (hpoint Y)) n hn

/-- **Only representative bounds are needed.** Let \(\Phi_n:C\to\operatorname{Arr}(D)\)
be arrow diagrams, \(P\) invariant under arrow isomorphisms, and \(S\) a finite
list of object representatives up to isomorphism. If each \(Y\in S\) individually
has an eventual \(P\)-bound, a uniform bound exists. The representative
isomorphisms first transport the individual bounds to all source objects.

Source: derived here. -/
theorem exists_holdsAbove_of_representative_eventual
    (P : MorphismProperty D) [P.RespectsIso] (Φ : ℕ → (C ⥤ Arrow D))
    (xs : List C)
    (hcover : ∀ X : C, ∃ Y : C, Y ∈ xs ∧ Nonempty (Y ≅ X))
    (hpoint : ∀ Y : C, Y ∈ xs → ∃ d : ℕ, ∀ n : ℕ, d < n → P ((Φ n).obj Y).hom) :
    ∃ d : ℕ, HoldsAbove P Φ d := by
  apply exists_holdsAbove_of_pointwise_eventual P Φ xs hcover
  intro X
  obtain ⟨Y, hY, ⟨e⟩⟩ := hcover X
  obtain ⟨d, hd⟩ := hpoint Y hY
  refine ⟨d, ?_⟩
  intro n hn
  exact (P.arrow_iso_iff ((Φ n).mapIso e)).mp (hd n hn)

/-- **Pointwise and uniform eventual properties agree with finite representatives.**
Let \(C,D\) be categories, \(\Phi_n:C\to\operatorname{Arr}(D)\) arrow diagrams,
and \(P\) invariant under arrow isomorphisms. If a finite list covers all
source objects up to isomorphism, a uniform \(P\)-bound exists exactly when
every source object individually has an eventual \(P\)-bound.

Source: derived here. -/
theorem exists_holdsAbove_iff_pointwise_eventual
    (P : MorphismProperty D) [P.RespectsIso] (Φ : ℕ → (C ⥤ Arrow D))
    (xs : List C) (hcover : ∀ X : C, ∃ Y : C, Y ∈ xs ∧ Nonempty (Y ≅ X)) :
    (∃ d : ℕ, HoldsAbove P Φ d) ↔
      ∀ X : C, ∃ d : ℕ, ∀ n : ℕ, d < n → P ((Φ n).obj X).hom := by
  constructor
  · rintro ⟨d, hd⟩ X
    exact ⟨d, fun n hn => hd n hn X⟩
  · exact exists_holdsAbove_of_pointwise_eventual P Φ xs hcover

/-- **An actual failure supplies a last degree under finite representative bounds.**
Let \(\Phi_n:C\to\operatorname{Arr}(D)\) be arrow diagrams and \(P\) invariant
under arrow isomorphisms. Suppose a finite representative list covers every
source object up to isomorphism and each representative is eventually \(P\).
An exact failure degree then exists exactly when the failure support is nonempty.
The finite maximum supplies the uniform bound; it does not supply a failure witness.

Source: derived here. -/
theorem exists_hasDimension_iff_of_representative_eventual
    (P : MorphismProperty D) [P.RespectsIso] (Φ : ℕ → (C ⥤ Arrow D))
    (xs : List C)
    (hcover : ∀ X : C, ∃ Y : C, Y ∈ xs ∧ Nonempty (Y ≅ X))
    (hpoint : ∀ Y : C, Y ∈ xs → ∃ d : ℕ, ∀ n : ℕ, d < n → P ((Φ n).obj Y).hom) :
    (∃ d : ℕ, HasDimension P Φ d) ↔ (arrowFailureSupport P Φ).Nonempty := by
  rw [exists_hasDimension_iff]
  constructor
  · rintro ⟨_, hnonempty⟩
    exact hnonempty
  · intro hnonempty
    exact ⟨exists_holdsAbove_of_representative_eventual P Φ xs hcover hpoint, hnonempty⟩

end CategoryTheory.FunctorFamily.ArrowFailure
