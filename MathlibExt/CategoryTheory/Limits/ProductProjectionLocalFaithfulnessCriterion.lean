/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ProductProjectionLocalZeroReflection

/-!
# Exact local projection injectivity from original dropped Hom-component uniqueness

For first projection C×D→C, original maps into X have independent first
and second components. If all maps into X.2 are unique, the projection is
locally injective on maps into X. Conversely, if C has a zero object, choose
zero first-domain maps to force uniqueness of all original D-maps into X.2.
The dual statement concerns maps out of X.2. These are exact local Hom-set
criteria, not global projection faithfulness or expected comparison outcomes.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroObject C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] {X : C × D}

/-- **Uniqueness of the actual dropped incoming Hom components gives local projection injectivity.**
For X and original h₂:∀Z,Subsingleton(Z→X.2), two original product arrows
with equal first projections have unique second components. Native product
Hom extensionality gives equality, without zero-object assumptions on D,
global projection faithfulness or a comparison-model outcome premise.

Source: derived here.
-/
theorem prod_fst_injective_into_of_unique_snd
    (h₂ : ∀ Z : D, Subsingleton (Z ⟶ X.2)) {Z : C × D} (a b : Z ⟶ X)
    (h : (CategoryTheory.Prod.fst C D).map a = (CategoryTheory.Prod.fst C D).map b) : a = b := by
  apply Prod.ext
  · exact h
  · exact (h₂ Z.2).elim a.2 b.2

/-- **Local projection injectivity forces uniqueness of all original dropped incoming components.**
For X, choose first domain0∈C and its unique arrow to X.1. Pair that
same original arrow with arbitrary a,b:Z→X.2. Their first projections agree,
so local injectivity equates the pairs and hence a=b, without a global
faithful projection or expected target model premise.

Source: derived here.
-/
theorem unique_snd_into_of_prod_fst_injective
    (h : ∀ {Z : C × D} (a b : Z ⟶ X),
      (CategoryTheory.Prod.fst C D).map a = (CategoryTheory.Prod.fst C D).map b → a = b) :
    ∀ Z : D, Subsingleton (Z ⟶ X.2) := by
  intro Z
  constructor
  intro a b
  have hp : ((0 : (0 : C) ⟶ X.1),a) = ((0 : (0 : C) ⟶ X.1),b) := h _ _ rfl
  exact congrArg Prod.snd hp

/-- **The actual first projection is locally injective into X exactly when dropped Hom components are unique.**
For X and C with zero object, both directions above characterize original
incoming arrow recovery. This weaker local condition may hold while global
projection faithfulness fails, and it supplies no expected kernel/cokernel comparison
outcome or finite-index premise.

Source: derived here.
-/
theorem prod_fst_injective_into_iff_unique_snd :
    (∀ {Z : C × D} (a b : Z ⟶ X),
      (CategoryTheory.Prod.fst C D).map a = (CategoryTheory.Prod.fst C D).map b → a = b) ↔
    ∀ Z : D, Subsingleton (Z ⟶ X.2) :=
  ⟨unique_snd_into_of_prod_fst_injective, prod_fst_injective_into_of_unique_snd⟩

/-- **Uniqueness of the actual dropped outgoing Hom components gives local projection injectivity.**
For X and original h₂:∀Z,Subsingleton(X.2→Z), two product arrows out
of X with equal first projections have unique second components. Native
Hom extensionality gives equality without global faithful projection or a
zero-object/cokernel comparison outcome on D supplied as a premise.

Source: derived here.
-/
theorem prod_fst_injective_out_of_unique_snd
    (h₂ : ∀ Z : D, Subsingleton (X.2 ⟶ Z)) {Z : C × D} (a b : X ⟶ Z)
    (h : (CategoryTheory.Prod.fst C D).map a = (CategoryTheory.Prod.fst C D).map b) : a = b := by
  apply Prod.ext
  · exact h
  · exact (h₂ Z.2).elim a.2 b.2

/-- **Local projection injectivity forces uniqueness of all original dropped outgoing components.**
For X, choose first target0∈C and the same original arrow X.1→0.
Pair it with arbitrary a,b:X.2→Z; equal projections and local injectivity
force a=b. This retains actual original components and assumes no global
projection faithfulness or target comparison model outcome.

Source: derived here.
-/
theorem unique_snd_out_of_prod_fst_injective
    (h : ∀ {Z : C × D} (a b : X ⟶ Z),
      (CategoryTheory.Prod.fst C D).map a = (CategoryTheory.Prod.fst C D).map b → a = b) :
    ∀ Z : D, Subsingleton (X.2 ⟶ Z) := by
  intro Z
  constructor
  intro a b
  have hp : ((0 : X.1 ⟶ (0 : C)),a) = ((0 : X.1 ⟶ (0 : C)),b) := h _ _ rfl
  exact congrArg Prod.snd hp

/-- **The actual first projection is locally injective out of X exactly when dropped Hom components are unique.**
For X and zero-object C, the exact local outgoing recovery criterion is
Subsingleton(X.2→Z) for every original Z. It is weaker than global projection
faithfulness and keeps native comparison outcomes as conclusions of later actual
arrow hypotheses, not fields of an expected target model.

Source: derived here.
-/
theorem prod_fst_injective_out_iff_unique_snd :
    (∀ {Z : C × D} (a b : X ⟶ Z),
      (CategoryTheory.Prod.fst C D).map a = (CategoryTheory.Prod.fst C D).map b → a = b) ↔
    ∀ Z : D, Subsingleton (X.2 ⟶ Z) :=
  ⟨unique_snd_out_of_prod_fst_injective, prod_fst_injective_out_of_unique_snd⟩

end CategoryTheory.Limits
