/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.Algebra.Homology.HomotopyCategory.ChainComplex

/-!
# Homotopy equivalences from degreewise split sequences

Let C be preadditive with a zero object and binary biproducts, and let S : X₁ → X₂ → X₃ be a
short complex of nonnegative chain complexes split in every degree. If X₃ is contractible, its
first map S.f : X₁ → X₂ is a homotopy equivalence. The chosen equivalence has forward map
exactly S.f; no abelian-category assumption or square-zero condition on the contracting homotopy
is required.
-/

@[expose] public section
noncomputable section

open CategoryTheory Category Limits HomologicalComplex

universe u v

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]
  (S : ShortComplex (ChainComplex C ℕ))
  (σ : ∀ n, (S.map (eval C (ComplexShape.down ℕ) n)).Splitting)
  (h : Homotopy (𝟙 S.X₃) 0)

include σ h

/-- A contractible quotient makes the actual first map a homotopy equivalence. -/
theorem homotopyEquivalences_f_of_degreewiseSplit :
    homotopyEquivalences C (ComplexShape.down ℕ) S.f :=
  (ChainComplex.homotopyEquivalences_shortComplexF_iff_of_degreewiseSplit S σ).2 ⟨h⟩

/-- Let C be preadditive with a zero object and binary biproducts. Let S : X₁ → X₂ → X₃ be a short
complex of natural-number-indexed chain complexes, choose a splitting of S in every degree, and
let h be a contracting homotopy of X₃, so id_X₃ is homotopic to zero. The resulting homotopy
equivalence X₁ ≃ₕ X₂ has forward chain map S.f. -/
def homotopyEquivOfDegreewiseSplit : HomotopyEquiv S.X₁ S.X₂ :=
  Classical.choose
    ((ChainComplex.homotopyEquivalences_shortComplexF_iff_of_degreewiseSplit S σ).2 ⟨h⟩)

/-- Let C be preadditive with a zero object and binary biproducts. Let S : X₁ → X₂ → X₃ be a short
complex of natural-number-indexed chain complexes, choose a splitting of S in every degree, and
let h be a contracting homotopy of X₃, so id_X₃ is homotopic to zero. The forward map of
homotopyEquivOfDegreewiseSplit S is exactly the first map S.f. -/
@[simp]
theorem homotopyEquivOfDegreewiseSplit_hom :
    (homotopyEquivOfDegreewiseSplit S σ h).hom = S.f :=
  Classical.choose_spec
    ((ChainComplex.homotopyEquivalences_shortComplexF_iff_of_degreewiseSplit S σ).2 ⟨h⟩)

end ChainComplex
