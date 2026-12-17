/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.DirectSumShiftMixedCompletionTerms
meta import Lean.Elab.Tactic.Omega

/-!
# Original mixed differential through the actual completion degree charts

For the direct-sum shift graded mixed complex, the degree-minus-one
product has lower coordinate $x_i$ at every original weight $i$.
The outgoing coordinate at positive weight $i+1$ is
$sx_{i+1}-x_i$, using the actual internal shift and the original mixed
map $-1$. The upper coordinate at weight zero is zero.

The actual term chart deletes only that zero upper column, so the
original product differential becomes the literal completed differential.
All other total degrees have zero source or zero target. These equations
supply the native component compatibility for the cochain isomorphism.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u

namespace CochainComplex.NegativeCyclic

variable (k : Type u) [CommRing k]

/-- **Original internal shift in each positive outgoing weight.**

At total degree $-1$ and positive weight $i+1$, the actual internal
part of the mixed-product differential sends the original lower
coefficient $x_{i+1}$ to $sx_{i+1}$.

Source: derived here. -/
theorem directSumShiftMixed_internal_lower (i : ℕ)
    (x : Coefficients (directSumShiftGradedMixed k) 0 (-1)) :
    ((directSumShiftGradedMixed k).weight ((i + 1 : ℕ) : ℤ)).d
        (-1 - 2 * ((i + 1 : ℕ) : ℤ)) (0 - 2 * ((i + 1 : ℕ) : ℤ)) (x (i + 1)) |>.val =
      directSumCoefficientShift k (x (i + 1)).val := by
  have hdegree : 0 - 2 * ((i + 1 : ℕ) : ℤ) =
      (-1 - 2 * ((i + 1 : ℕ) : ℤ)) + 1 := by omega
  rw [hdegree]
  change (directSumShiftWeightDifferential k ((i + 1 : ℕ) : ℤ)
      (-1 - 2 * ((i + 1 : ℕ) : ℤ)) (x (i + 1))).val = _
  rw [directSumShiftWeightDifferentialLinear_val]
  have h : 0 < ((i + 1 : ℕ) : ℤ) ∧
      -1 - 2 * ((i + 1 : ℕ) : ℤ) = -2 * ((i + 1 : ℕ) : ℤ) - 1 := by
    constructor <;> omega
  rw [if_pos h]

/-- **Original minus-identity incoming mixed coefficient.**

At total degree $-1$, the incoming mixed term in positive weight $i+1$
is exactly $-x_i$. The equation keeps the actual weight transport from
$i+1$ to the original successor-column label.

Source: derived here. -/
theorem directSumShiftMixed_incoming_lower (i : ℕ)
    (x : Coefficients (directSumShiftGradedMixed k) 0 (-1)) :
    (incoming (directSumShiftGradedMixed k) 0 (-1) (i + 1) x).val = -(x i).val := by
  have hw : (0 : ℤ) + (i : ℤ) = (i : ℤ) := by omega
  have hw' : ((0 : ℤ) + (i : ℤ)) + 1 = (0 : ℤ) + ((i + 1 : ℕ) : ℤ) := by omega
  have hn : (-1 : ℤ) + 1 - 2 * ((i + 1 : ℕ) : ℤ) =
      (-1 - 2 * (i : ℤ)) - 1 := by omega
  simp only [incoming]
  simp only [hw, ← hw', eqToHom_refl, ModuleCat.hom_id, LinearMap.id_comp]
  rw [hn, directSumShiftWeightEpsilon_v]
  change (directSumShiftWeightMixedLinear k (i : ℤ) (-1 - 2 * (i : ℤ)) (x i)).val = _
  rw [directSumShiftWeightMixedLinear_val]
  have h : 0 ≤ (i : ℤ) ∧ -1 - 2 * (i : ℤ) = -2 * (i : ℤ) - 1 := by
    constructor <;> omega
  rw [if_pos h]

/-- **Literal original lower-to-upper completed differential coordinate.**

For every positive weight, the original graded mixed product differential
has coefficient $sx_{i+1}-x_i$. Thus the upper degree chart sends its
coordinate $i+1$ to the original completed coordinate $i$.

Source: derived here. -/
theorem directSumShiftMixed_differential_lower (i : ℕ)
    (x : Coefficients (directSumShiftGradedMixed k) 0 (-1)) :
    (differential (directSumShiftGradedMixed k) 0 (-1) x (i + 1)).val =
      directSumCoefficientShift k (x (i + 1)).val - (x i).val := by
  change (((directSumShiftGradedMixed k).weight ((i + 1 : ℕ) : ℤ)).d
      (-1 - 2 * ((i + 1 : ℕ) : ℤ)) (0 - 2 * ((i + 1 : ℕ) : ℤ)) (x (i + 1)) +
      incoming (directSumShiftGradedMixed k) 0 (-1) (i + 1) x).val = _
  rw [directSumShiftMixed_internal_lower, directSumShiftMixed_incoming_lower]
  exact (sub_eq_add_neg _ _).symm

/-- **Actual differential compatibility of original mixed and completion terms.**

In every total degree $n$, the explicit term chart intertwines the
original mixed-product differential with the native literal completion
differential. Degree $-1$ uses $sx_{i+1}-x_i$; every other degree
vanishes through the actual support conditions.

Source: derived here. -/
theorem directSumShiftMixedCompletionTerm_differential (n : ℤ) :
    differential (directSumShiftGradedMixed k) 0 n ≫
        (directSumShiftMixedCompletionTermIso k (n + 1)).hom =
      (directSumShiftMixedCompletionTermIso k n).hom ≫
        ModuleCat.ofHom (directSumShiftCompletionDegreeDifferential k n) := by
  ext x
  apply Subtype.ext
  apply Prod.ext
  · funext i
    by_cases hn : n + 1 = -1
    · have hx : x = 0 := by
        funext j
        apply Subtype.ext
        exact directSumShiftMixed_coefficient_zero k n j (by omega) (x j)
      subst x
      simp [directSumShiftMixedCompletionTermIso, directSumShiftMixedCompletionTermLinear,
        directSumShiftCompletionDegreeDifferential]
    · simp [directSumShiftMixedCompletionTermIso, directSumShiftMixedCompletionTermLinear,
        directSumShiftCompletionDegreeDifferential, hn]
  · funext i
    by_cases hn : n = -1
    · subst n
      simpa [directSumShiftMixedCompletionTermIso, directSumShiftMixedCompletionTermLinear,
        directSumShiftCompletionDegreeDifferential, directSumShiftCompletedDifferential] using
        directSumShiftMixed_differential_lower k i x
    · have hn' : n + 1 ≠ 0 := by omega
      simp [directSumShiftMixedCompletionTermIso, directSumShiftMixedCompletionTermLinear,
        directSumShiftCompletionDegreeDifferential, hn, hn']

/-- **Earned actual original graded-mixed negative-cyclic completion isomorphism.**

The original negative-cyclic product complex at starting weight zero is
isomorphic to the literal completion complex through the actual term
charts. Its differential compatibility is the proven original internal
shift and minus-identity mixed formula, not a supplied comparison.

Source: derived here. -/
def directSumShiftOriginalNegativeCyclicCompletionIso :
    negativeCyclicComplex (directSumShiftGradedMixed k) 0 ≅ directSumShiftCompletionComplex k :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => negativeCyclicTermIso (directSumShiftGradedMixed k) 0 n ≪≫
      directSumShiftMixedCompletionTermIso k n)
    (fun n m h => by
      have hm : n + 1 = m := h
      subst m
      dsimp only [Iso.trans_hom]
      rw [Category.assoc, ← directSumShiftMixedCompletionTerm_differential,
        ← Category.assoc, ← negativeCyclicComplex_differential]
      rfl)

end CochainComplex.NegativeCyclic
