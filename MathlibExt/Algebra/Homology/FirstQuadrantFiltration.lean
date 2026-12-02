/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.Algebra.Homology.PartialTotalCoordinates
public import MathlibExt.Algebra.Homology.FirstQuadrantTotal

public meta import Lean.Elab.Tactic.Omega

/-!
# Degreewise retractions of the canonical partial-total inclusion

For a first-quadrant bicomplex in a preadditive category with a zero object and finite
coproducts, the canonical inclusion of a partial total admits a retraction in every degree.
The retraction retains cells in horizontal degrees at most the cut and kills the others.
It is degreewise data, without a chain-map assertion. Once the cut contains the total degree,
the same inclusion is an isomorphism; no abelian hypothesis is needed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasFiniteCoproducts C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- The degreewise retraction to the canonical partial total, retaining exactly the cells
with horizontal index at most the cut. -/
noncomputable def totalToHorizontalFilteredTotal (p n : ℕ) :
    (K.total (ComplexShape.down ℕ)).X n ⟶ (K.partialTotal p).X n :=
  K.totalDesc (fun i j hij =>
    if hi : i ≤ p then K.partialTotalComponent p ⟨i, Nat.lt_succ_of_le hi⟩ j n hij
    else 0)

/-- Each full-total cell has its retained partial-total coordinate, or zero outside the cut. -/
@[reassoc]
theorem ιTotal_totalToHorizontalFilteredTotal (p n i j : ℕ) (hij : i + j = n) :
    K.ιTotal (ComplexShape.down ℕ) i j n hij ≫ totalToHorizontalFilteredTotal K p n =
      if hi : i ≤ p then K.partialTotalComponent p ⟨i, Nat.lt_succ_of_le hi⟩ j n hij
      else 0 :=
  K.ι_totalDesc _ i j hij

private theorem partialTotal_degree_hom_ext (p n : ℕ) {Y : C}
    {f g : (K.partialTotal p).X n ⟶ Y}
    (h : ∀ (i : Fin (p + 1)) (j : ℕ) (hij : i.1 + j = n),
      K.partialTotalComponent p i j n hij ≫ f = K.partialTotalComponent p i j n hij ≫ g) :
    f = g := by
  let hPT : (K.firstStupidTrunc p).total (ComplexShape.down ℕ) =
      K.partialTotal p := rfl
  let toPartial : ((K.firstStupidTrunc p).total (ComplexShape.down ℕ)).X n ⟶
      (K.partialTotal p).X n :=
    eqToHom (congrArg (fun L => L.X n) hPT)
  letI toPartial_epi : Epi toPartial :=
    inferInstanceAs (Epi (eqToHom (congrArg (fun L => L.X n) hPT)))
  apply (cancel_epi toPartial).1
  apply HomologicalComplex₂.total.hom_ext
  intro i j hij
  by_cases hi : i < p + 1
  · let i' : Fin (p + 1) := ⟨i, hi⟩
    let e := ComplexShape.embeddingDownNatInitialSegment p
    have he : e.f i' = i := rfl
    let hST : K.stupidTrunc e = K.firstStupidTrunc p := rfl
    let toStage : ((K.stupidTrunc e).X i).X j ⟶ ((K.firstStupidTrunc p).X i).X j :=
      eqToHom (congrArg (fun L => (L.X i).X j) hST)
    letI toStage_epi : Epi toStage :=
      inferInstanceAs (Epi (eqToHom (congrArg (fun L => (L.X i).X j) hST)))
    have hcoord : K.partialTotalComponent p i' j n hij =
        (K.stupidTruncXIso e he).inv.f j ≫ toStage ≫
          (K.firstStupidTrunc p).ιTotal (ComplexShape.down ℕ) i j n hij ≫ toPartial := by
      rfl
    apply (cancel_epi ((K.stupidTruncXIso e he).inv.f j ≫ toStage)).1
    have hc := h i' j hij
    rw [hcoord] at hc
    simpa only [Category.assoc] using hc
  · have hz : IsZero (((K.firstStupidTrunc p).X i).X j) := by
      apply (HomologicalComplex.eval C (ComplexShape.down ℕ) j).map_isZero
      apply K.isZero_stupidTrunc_X (ComplexShape.embeddingDownNatInitialSegment p)
      intro a ha
      change a.1 = i at ha
      omega
    exact hz.eq_of_src _ _

/-- The canonical partial-total inclusion followed by its degreewise retraction is identity. -/
theorem horizontalFilteredTotalToTotal_comp_retraction (p n : ℕ) :
    (K.partialTotalι p).f n ≫ totalToHorizontalFilteredTotal K p n =
      𝟙 ((K.partialTotal p).X n) := by
  apply partialTotal_degree_hom_ext K p n
  intro i j hij
  rw [← Category.assoc, K.partialTotalComponent_comp_partialTotalι,
    ιTotal_totalToHorizontalFilteredTotal, dif_pos (Nat.le_of_lt_succ i.2)]
  exact (Category.comp_id _).symm

/-- Split-monomorphism data for each degree of the canonical partial-total inclusion. -/
noncomputable def horizontalFilteredTotalToTotalSplitMono (p n : ℕ) :
    SplitMono ((K.partialTotalι p).f n) where
  retraction := totalToHorizontalFilteredTotal K p n
  id := horizontalFilteredTotalToTotal_comp_retraction K p n

/-- When n≤p, every full-total degree-n cell is retained by the degreewise retraction. -/
theorem totalToHorizontalFilteredTotal_comp_toTotal_of_le (p n : ℕ) (h : n ≤ p) :
    totalToHorizontalFilteredTotal K p n ≫ (K.partialTotalι p).f n =
      𝟙 ((K.total (ComplexShape.down ℕ)).X n) := by
  apply HomologicalComplex₂.total.hom_ext
  intro i j hij
  change i + j = n at hij
  have hi : i ≤ p := by omega
  rw [← Category.assoc, ιTotal_totalToHorizontalFilteredTotal, dif_pos hi,
    K.partialTotalComponent_comp_partialTotalι]
  exact (Category.comp_id _).symm

/-- The canonical partial-total inclusion is a degree-n isomorphism once n≤p, under
preadditivity and finite coproducts alone. Its inverse is the explicit retained-cell retraction. -/
noncomputable def horizontalFilteredTotalIsoOfLE (p n : ℕ) (h : n ≤ p) :
    (K.partialTotal p).X n ≅ (K.total (ComplexShape.down ℕ)).X n where
  hom := (K.partialTotalι p).f n
  inv := totalToHorizontalFilteredTotal K p n
  hom_inv_id := horizontalFilteredTotalToTotal_comp_retraction K p n
  inv_hom_id := totalToHorizontalFilteredTotal_comp_toTotal_of_le K p n h

end HomologicalComplex₂

end
