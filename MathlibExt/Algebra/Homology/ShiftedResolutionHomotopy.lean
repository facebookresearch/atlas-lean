/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.ResolutionProductTail
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Adjacent-cut resolution homotopies

A chain homotopy raises resolution degree by one. Its actual components
therefore give a homotopy from the source tail at p to the target tail at
p+1. The lower-edge term at resolution p+1 retains the source differential
into p. Compatibility with a later pair of cuts retains the upper edge too.

The construction uses degreewise truncation inclusions together with the
actual chain-map projections. It does not make an inclusion of resolution
tails into a chain map.
-/

@[expose] public section

open CategoryTheory Limits

universe u v

namespace HomologicalComplex

noncomputable section

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L : ChainComplex C ℤ} {f g : K ⟶ L}

abbrev resolutionEmbedding (p : ℤ) :
    ((ComplexShape.up ℕ).symm).Embedding (ComplexShape.down ℤ) :=
  resolutionTailEmbedding p

private theorem resolutionProjection_inclusion (K : ChainComplex C ℤ)
    (p i : ℤ) (hi : p ≤ i) :
    (K.πStupidTrunc (resolutionEmbedding p)).f i ≫
      K.ιStupidTruncf (resolutionEmbedding p) i = 𝟙 _ := by
  obtain ⟨a, rfl⟩ := Int.le.dest hi
  change K.πStupidTruncf (resolutionTailEmbedding p)
      ((resolutionTailEmbedding p).f a) ≫
    K.ιStupidTruncf (resolutionTailEmbedding p) ((resolutionTailEmbedding p).f a) = 𝟙 _
  exact resolutionStupidTruncf_projection_section K p a

private theorem resolutionTrunc_isZero (K : ChainComplex C ℤ)
    (p i : ℤ) (hi : i < p) :
    IsZero ((K.stupidTrunc (resolutionEmbedding p)).X i) :=
  K.isZero_stupidTrunc_X (resolutionEmbedding p) i (by
    intro a ha
    change p + (a : ℤ) = i at ha
    omega)

private theorem resolutionProjection_zero (K : ChainComplex C ℤ)
    (p i : ℤ) (hi : i < p) :
    (K.πStupidTrunc (resolutionEmbedding p)).f i = 0 :=
  (resolutionTrunc_isZero K p i hi).eq_of_tgt _ _

/-- An actual chain map followed by the original adjacent-cut projection. -/
def resolutionStupidTruncShiftMap (f : K ⟶ L) (p : ℤ) :
    K.stupidTrunc (resolutionEmbedding p) ⟶
      L.stupidTrunc (resolutionEmbedding (p + 1)) :=
  stupidTruncMap f (resolutionEmbedding p) ≫
    L.resolutionStupidTruncCut p (p + 1) (by omega)

private theorem resolutionStupidTruncShiftMap_projection (f : K ⟶ L)
    (p i : ℤ) :
    (K.πStupidTrunc (resolutionEmbedding p)).f i ≫
        (resolutionStupidTruncShiftMap f p).f i =
      f.f i ≫ (L.πStupidTrunc (resolutionEmbedding (p + 1))).f i := by
  have h := congrArg (fun m => m.f i)
    (πStupidTrunc_naturality f (resolutionEmbedding p))
  simp only [HomologicalComplex.comp_f] at h
  dsimp only [resolutionStupidTruncShiftMap]
  rw [HomologicalComplex.comp_f, ← Category.assoc, h, Category.assoc]
  have hc := congrArg (fun m => m.f i)
    (L.πStupidTrunc_resolutionStupidTruncCut p (p + 1) (by omega))
  simpa only [HomologicalComplex.comp_f] using congrArg (fun m => f.f i ≫ m) hc

def resolutionShiftHom (h : Homotopy f g) (p i j : ℤ) :
    (K.stupidTrunc (resolutionEmbedding p)).X i ⟶
      (L.stupidTrunc (resolutionEmbedding (p + 1))).X j :=
  K.ιStupidTruncf (resolutionEmbedding p) i ≫ h.hom i j ≫
    (L.πStupidTrunc (resolutionEmbedding (p + 1))).f j

@[reassoc]
private theorem resolutionShiftHom_projection (h : Homotopy f g)
    (p i j : ℤ) (hi : p ≤ i) :
    (K.πStupidTrunc (resolutionEmbedding p)).f i ≫
        resolutionShiftHom h p i j =
      h.hom i j ≫ (L.πStupidTrunc (resolutionEmbedding (p + 1))).f j := by
  dsimp only [resolutionShiftHom]
  rw [← Category.assoc, resolutionProjection_inclusion K p i hi, Category.id_comp]

private theorem resolutionShiftHom_dNext (h : Homotopy f g)
    (p i : ℤ) (hi : p + 1 ≤ i) :
    (K.πStupidTrunc (resolutionEmbedding p)).f i ≫
        dNext i (resolutionShiftHom h p) =
      dNext i h.hom ≫ (L.πStupidTrunc (resolutionEmbedding (p + 1))).f i := by
  have hr : (ComplexShape.down ℤ).Rel i (i - 1) := by change i - 1 + 1 = i; omega
  rw [dNext_eq _ hr, dNext_eq _ hr, ← Category.assoc,
    (K.πStupidTrunc (resolutionEmbedding p)).comm i (i - 1),
    Category.assoc, resolutionShiftHom_projection h p (i - 1) i (by omega),
    Category.assoc]

private theorem resolutionShiftHom_prevD (h : Homotopy f g)
    (p i : ℤ) (hi : p + 1 ≤ i) :
    (K.πStupidTrunc (resolutionEmbedding p)).f i ≫
        prevD i (resolutionShiftHom h p) =
      prevD i h.hom ≫ (L.πStupidTrunc (resolutionEmbedding (p + 1))).f i := by
  have hr : (ComplexShape.down ℤ).Rel (i + 1) i := by change i + 1 = i + 1; rfl
  rw [prevD_eq _ hr, prevD_eq _ hr, ← Category.assoc,
    resolutionShiftHom_projection h p i (i + 1) (by omega), Category.assoc,
    (L.πStupidTrunc (resolutionEmbedding (p + 1))).comm (i + 1) i,
    ← Category.assoc]

/-- The original chain homotopy restricts to the adjacent pair of actual
resolution cuts, with its lower-edge differential retained. -/
def Homotopy.resolutionStupidTruncShift (h : Homotopy f g) (p : ℤ) :
    Homotopy (resolutionStupidTruncShiftMap f p)
      (resolutionStupidTruncShiftMap g p) where
  hom := resolutionShiftHom h p
  zero i j hij := by
    dsimp only [resolutionShiftHom]
    rw [h.zero i j hij, CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero]
  comm i := by
    by_cases hi : i < p + 1
    · exact (resolutionTrunc_isZero L (p + 1) i hi).eq_of_tgt _ _
    · have hi' : p + 1 ≤ i := le_of_not_gt hi
      apply (cancel_epi ((K.πStupidTrunc (resolutionEmbedding p)).f i)).1
      rw [resolutionStupidTruncShiftMap_projection, h.comm i]
      simp only [CategoryTheory.Preadditive.add_comp, CategoryTheory.Preadditive.comp_add]
      rw [resolutionShiftHom_dNext h p i hi', resolutionShiftHom_prevD h p i hi',
        resolutionStupidTruncShiftMap_projection]

/-- The homotopy components commute with a later adjacent pair of cuts.
The target upper cut is b+1, so a source component below b cannot cross
that edge through a degree-one homotopy. -/
theorem Homotopy.resolutionStupidTruncShift_cut_naturality
    (h : Homotopy f g) (p b : ℤ) (hpb : p ≤ b) (i j : ℤ) :
    (h.resolutionStupidTruncShift p).hom i j ≫
        (L.resolutionStupidTruncCut (p + 1) (b + 1) (by omega)).f j =
      (K.resolutionStupidTruncCut p b hpb).f i ≫
        (h.resolutionStupidTruncShift b).hom i j := by
  by_cases hji : (ComplexShape.down ℤ).Rel j i
  · have hj : j = i + 1 := by change i + 1 = j at hji; omega
    by_cases hp : p ≤ i
    · apply (cancel_epi ((K.πStupidTrunc (resolutionEmbedding p)).f i)).1
      rw [← Category.assoc, resolutionShiftHom_projection h p i j hp]
      have hKcut := congrArg (fun m => m.f i)
        (K.πStupidTrunc_resolutionStupidTruncCut p b hpb)
      have hLcut := congrArg (fun m => m.f j)
        (L.πStupidTrunc_resolutionStupidTruncCut (p + 1) (b + 1) (by omega))
      simp only [HomologicalComplex.comp_f] at hKcut hLcut
      rw [Category.assoc, hLcut, ← Category.assoc, hKcut]
      by_cases hb : b ≤ i
      · exact (resolutionShiftHom_projection h b i j hb).symm
      · have hib : i < b := lt_of_not_ge hb
        have hjb : j < b + 1 := by omega
        have hz := resolutionProjection_zero L (b + 1) j hjb
        dsimp only [Homotopy.resolutionStupidTruncShift, resolutionShiftHom]
        rw [hz]
        simp only [comp_zero, zero_comp]
    · have hip : i < p := lt_of_not_ge hp
      exact (resolutionTrunc_isZero K p i hip).eq_of_src _ _
  · rw [(h.resolutionStupidTruncShift p).zero i j hji,
      (h.resolutionStupidTruncShift b).zero i j hji, zero_comp, comp_zero]

/-- Compatible original homotopy components remain compatible under the
actual shifted cuts. This is degreewise naturality, not a chain inclusion
of a resolution tail. -/
theorem Homotopy.resolutionStupidTruncShift_naturality
    {K' L' : ChainComplex C ℤ} {f' g' : K' ⟶ L'}
    (h : Homotopy f g) (h' : Homotopy f' g') (a : K ⟶ K') (b : L ⟶ L')
    (hc : ∀ i j : ℤ, a.f i ≫ h'.hom i j = h.hom i j ≫ b.f j)
    (p i j : ℤ) :
    (stupidTruncMap a (resolutionEmbedding p)).f i ≫
        (h'.resolutionStupidTruncShift p).hom i j =
      (h.resolutionStupidTruncShift p).hom i j ≫
        (stupidTruncMap b (resolutionEmbedding (p + 1))).f j := by
  by_cases hi : p ≤ i
  · apply (cancel_epi ((K.πStupidTrunc (resolutionEmbedding p)).f i)).1
    change (K.πStupidTrunc (resolutionEmbedding p)).f i ≫
        (stupidTruncMap a (resolutionEmbedding p)).f i ≫
          (h'.resolutionStupidTruncShift p).hom i j =
      (K.πStupidTrunc (resolutionEmbedding p)).f i ≫
        (h.resolutionStupidTruncShift p).hom i j ≫
          (stupidTruncMap b (resolutionEmbedding (p + 1))).f j
    calc
      (K.πStupidTrunc (resolutionEmbedding p)).f i ≫
          (stupidTruncMap a (resolutionEmbedding p)).f i ≫
            (h'.resolutionStupidTruncShift p).hom i j =
        a.f i ≫ h'.hom i j ≫
          (L'.πStupidTrunc (resolutionEmbedding (p + 1))).f j := by
        rw [πStupidTrunc_f_naturality_assoc,
          resolutionShiftHom_projection h' p i j hi]
      _ = h.hom i j ≫ b.f j ≫
          (L'.πStupidTrunc (resolutionEmbedding (p + 1))).f j := by
        rw [← Category.assoc, hc, Category.assoc]
      _ = (K.πStupidTrunc (resolutionEmbedding p)).f i ≫
          (h.resolutionStupidTruncShift p).hom i j ≫
            (stupidTruncMap b (resolutionEmbedding (p + 1))).f j := by
        rw [resolutionShiftHom_projection_assoc h p i j hi,
          πStupidTrunc_f_naturality]
  · exact (resolutionTrunc_isZero K p i (lt_of_not_ge hi)).eq_of_src _ _

end

end HomologicalComplex
