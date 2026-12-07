/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalCoordinates
public import MathlibExt.Algebra.Homology.PartialTotalCokernel
import Mathlib.Tactic

/-!
# Degreewise retained-cell extensionality for partial totals

Morphisms from a partial-total term are determined by its original retained-cell
coprojections. This degreewise form supports actual lifts of homotopy components
through short exact partial-total sequences.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasFiniteCoproducts C]
  (K : HomologicalComplex₂ C (.down ℕ) (.down ℕ))

/-- Original retained-cell coprojections determine a morphism from an actual
partial-total term, without a supplied coproduct identification. -/
theorem partialTotal_degree_hom_ext (p n : ℕ) {X : C}
    {f g : (K.partialTotal p).X n ⟶ X}
    (h : ∀ (i : Fin (p + 1)) (j : ℕ) (hj : i.1 + j = n),
      K.partialTotalComponent p i j n hj ≫ f =
        K.partialTotalComponent p i j n hj ≫ g) : f = g := by
  apply total.hom_ext
  intro i j hij
  by_cases hi : i < p + 1
  · let i' : Fin (p + 1) := ⟨i, hi⟩
    let e := ComplexShape.embeddingDownNatInitialSegment p
    have he : e.f i' = i := rfl
    apply (cancel_epi ((K.stupidTruncXIso e he).inv.f j)).1
    have hc := h i' j hij
    unfold partialTotalComponent at hc
    dsimp only at hc
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc] using hc
  · have hz : IsZero (((K.firstStupidTrunc p).X i).X j) := by
      apply (HomologicalComplex.eval C (.down ℕ) j).map_isZero
      apply K.isZero_stupidTrunc_X (ComplexShape.embeddingDownNatInitialSegment p)
      intro a ha
      change a.1 = i at ha
      omega
    exact hz.eq_of_src _ _
/-- The actual retained-cell projection is a degreewise retraction of the
native partial-total inclusion. It is not asserted to be a chain map. -/
def partialTotalDegreeRetraction (p n : ℕ) :
    (K.total (.down ℕ)).X n ⟶ (K.partialTotal p).X n :=
  K.totalDesc (fun i j hij =>
    if hi : i < p + 1 then K.partialTotalComponent p ⟨i, hi⟩ j n hij else 0)

/-- The original retained-cell inclusion followed by its degreewise
projection is identity. -/
@[reassoc (attr := simp)]
theorem partialTotalι_degreeRetraction (p n : ℕ) :
    (K.partialTotalι p).f n ≫ K.partialTotalDegreeRetraction p n =
      𝟙 ((K.partialTotal p).X n) := by
  apply K.partialTotal_degree_hom_ext p n
  intro i j hij
  rw [partialTotalComponent_comp_partialTotalι_assoc]
  dsimp only [partialTotalDegreeRetraction]
  rw [ι_totalDesc]
  simp only [dif_pos i.isLt, Category.comp_id]

section Abelian

variable {A : Type u} [Category.{v} A] [Abelian A]
  (B : HomologicalComplex₂ A (.down ℕ) (.down ℕ))

/-- The actual partial-total cokernel sequence has a native degreewise
splitting, earned from its retained-cell retraction. -/
def partialTotalCokernelDegreeSplitting (p n : ℕ) :
    ((B.partialTotalCokernelShortComplex p).map
      (HomologicalComplex.eval A (.down ℕ) n)).Splitting := by
  let h := (B.partialTotalCokernelShortExact p).map_of_exact
    (HomologicalComplex.eval A (.down ℕ) n)
  exact ShortComplex.Splitting.ofExactOfRetraction _ h.exact
    (B.partialTotalDegreeRetraction p n)
    (B.partialTotalι_degreeRetraction p n) h.epi_g

end Abelian
end HomologicalComplex₂
