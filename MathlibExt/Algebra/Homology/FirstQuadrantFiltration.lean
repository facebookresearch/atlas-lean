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

The original bounded-coproduct coordinate maps are retained alongside the
canonical partial total. Their stage comparison is earned from the actual
inclusions and retained-cell retractions, without a supplied isomorphism.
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
noncomputable def totalToPartialTotal (p n : ℕ) :
    (K.total (ComplexShape.down ℕ)).X n ⟶ (K.partialTotal p).X n :=
  K.totalDesc (fun i j hij =>
    if hi : i ≤ p then K.partialTotalComponent p ⟨i, Nat.lt_succ_of_le hi⟩ j n hij
    else 0)

/-- Each full-total cell has its retained partial-total coordinate, or zero outside the cut. -/
@[reassoc]
theorem ιTotal_totalToPartialTotal (p n i j : ℕ) (hij : i + j = n) :
    K.ιTotal (ComplexShape.down ℕ) i j n hij ≫ totalToPartialTotal K p n =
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
  let _ : Epi toPartial :=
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
    let _ : Epi toStage :=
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
theorem partialTotalι_f_comp_totalToPartialTotal (p n : ℕ) :
    (K.partialTotalι p).f n ≫ totalToPartialTotal K p n =
      𝟙 ((K.partialTotal p).X n) := by
  apply partialTotal_degree_hom_ext K p n
  intro i j hij
  rw [← Category.assoc, K.partialTotalComponent_comp_partialTotalι,
    ιTotal_totalToPartialTotal, dite_eq_left (Nat.le_of_lt_succ i.2)]
  exact (Category.comp_id _).symm

/-- Split-monomorphism data for each degree of the canonical partial-total inclusion. -/
noncomputable def partialTotalι_f_splitMono (p n : ℕ) :
    SplitMono ((K.partialTotalι p).f n) where
  retraction := totalToPartialTotal K p n
  id := partialTotalι_f_comp_totalToPartialTotal K p n

/-- When n≤p, every full-total degree-n cell is retained by the degreewise retraction. -/
theorem totalToPartialTotal_comp_partialTotalι_f_of_le (p n : ℕ) (h : n ≤ p) :
    totalToPartialTotal K p n ≫ (K.partialTotalι p).f n =
      𝟙 ((K.total (ComplexShape.down ℕ)).X n) := by
  apply HomologicalComplex₂.total.hom_ext
  intro i j hij
  change i + j = n at hij
  have hi : i ≤ p := by omega
  rw [← Category.assoc, ιTotal_totalToPartialTotal, dite_eq_left hi,
    K.partialTotalComponent_comp_partialTotalι]
  exact (Category.comp_id _).symm

/-- The canonical partial-total inclusion is a degree-n isomorphism once n≤p, under
preadditivity and finite coproducts alone. Its inverse is the explicit retained-cell retraction. -/
noncomputable def partialTotalXIsoOfLE (p n : ℕ) (h : n ≤ p) :
    (K.partialTotal p).X n ≅ (K.total (ComplexShape.down ℕ)).X n where
  hom := (K.partialTotalι p).f n
  inv := totalToPartialTotal K p n
  hom_inv_id := partialTotalι_f_comp_totalToPartialTotal K p n
  inv_hom_id := totalToPartialTotal_comp_partialTotalι_f_of_le K p n h

end HomologicalComplex₂

end

noncomputable section

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasFiniteCoproducts C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ)
    (ComplexShape.down ℕ))

/-- Degree `n` of the horizontal filtration at stage `k`. -/
noncomputable def horizontalFilteredTotalObj (k n : ℕ) : C :=
  ∐ fun pq : DownNatHorizontalFilteredFiber n k =>
    (K.X pq.val.val.1).X pq.val.val.2

/-- Inclusion of one allowed bidegree in a horizontal filtration object. -/
noncomputable def horizontalFilteredTotalι (k n : ℕ)
    (pq : DownNatHorizontalFilteredFiber n k) :
    (K.X pq.val.val.1).X pq.val.val.2 ⟶
      horizontalFilteredTotalObj K k n :=
  by
    change (K.X pq.val.val.1).X pq.val.val.2 ⟶
      ∐ fun pq : DownNatHorizontalFilteredFiber n k =>
        (K.X pq.val.val.1).X pq.val.val.2
    exact Sigma.ι (fun pq : DownNatHorizontalFilteredFiber n k =>
      (K.X pq.val.val.1).X pq.val.val.2) pq

/-- Inclusion of the horizontal filtration object into the full total
degree. -/
noncomputable def horizontalFilteredTotalToTotal (k n : ℕ) :
    horizontalFilteredTotalObj K k n ⟶
      (K.total (ComplexShape.down ℕ)).X n :=
  by
    change (∐ fun pq : DownNatHorizontalFilteredFiber n k =>
        (K.X pq.val.val.1).X pq.val.val.2) ⟶
      ∐ fun pq : DownNatTotalFiber n =>
        (K.X pq.val.1).X pq.val.2
    exact Sigma.map'
      (fun pq : DownNatHorizontalFilteredFiber n k => pq.1)
      (fun _ => 𝟙 _)

omit [HasZeroObject C] in
@[reassoc (attr := simp)]
theorem horizontalFilteredTotalι_toTotal (k n : ℕ)
    (pq : DownNatHorizontalFilteredFiber n k) :
    horizontalFilteredTotalι K k n pq ≫
        horizontalFilteredTotalToTotal K k n =
      K.ιTotal (ComplexShape.down ℕ) pq.val.val.1 pq.val.val.2 n
        pq.val.property := by
  unfold horizontalFilteredTotalι horizontalFilteredTotalToTotal
  change Sigma.ι (fun pq : DownNatHorizontalFilteredFiber n k =>
      (K.X pq.val.val.1).X pq.val.val.2) pq ≫
      Sigma.map'
        (f := fun pq : DownNatTotalFiber n =>
          (K.X pq.val.1).X pq.val.2)
        (g := fun pq : DownNatHorizontalFilteredFiber n k =>
          (K.X pq.val.val.1).X pq.val.val.2)
        (fun pq : DownNatHorizontalFilteredFiber n k => pq.1)
        (fun pq => 𝟙 ((K.X pq.val.val.1).X pq.val.val.2)) =
    Sigma.ι (fun pq : DownNatTotalFiber n =>
      (K.X pq.val.1).X pq.val.2) pq.1
  exact (Sigma.ι_comp_map'
    (f := fun pq : DownNatTotalFiber n =>
      (K.X pq.val.1).X pq.val.2)
    (g := fun pq : DownNatHorizontalFilteredFiber n k =>
      (K.X pq.val.val.1).X pq.val.val.2)
    (fun pq : DownNatHorizontalFilteredFiber n k => pq.1)
    (fun pq => 𝟙 ((K.X pq.val.val.1).X pq.val.val.2)) pq).trans
      (Category.id_comp _)

/-- Projection from the full total degree onto horizontal coordinates at
most `k`. -/
noncomputable def totalToHorizontalFilteredTotal (k n : ℕ) :
    (K.total (ComplexShape.down ℕ)).X n ⟶
      horizontalFilteredTotalObj K k n :=
  K.totalDesc (fun p q h =>
    if hp : p ≤ k then
      horizontalFilteredTotalι K k n ⟨⟨(p, q), h⟩, hp⟩
    else 0)

omit [HasZeroObject C] in
@[reassoc]
theorem ιTotal_totalToHorizontalFilteredTotal
    (k n p q : ℕ) (h : p + q = n) :
    K.ιTotal (ComplexShape.down ℕ) p q n h ≫
        totalToHorizontalFilteredTotal K k n =
      if hp : p ≤ k then
        horizontalFilteredTotalι K k n ⟨⟨(p, q), h⟩, hp⟩
      else 0 := by
  exact K.ι_totalDesc _ p q h

omit [HasZeroObject C] in
/-- The filtration inclusion is split by the coordinate projection. -/
theorem horizontalFilteredTotalToTotal_comp_retraction (k n : ℕ) :
    horizontalFilteredTotalToTotal K k n ≫
        totalToHorizontalFilteredTotal K k n =
      𝟙 (horizontalFilteredTotalObj K k n) := by
  apply Sigma.hom_ext
  rintro ⟨pq, hp⟩
  have hincl := horizontalFilteredTotalι_toTotal K k n ⟨pq, hp⟩
  change Sigma.ι (fun pq : DownNatHorizontalFilteredFiber n k =>
      (K.X pq.val.val.1).X pq.val.val.2) ⟨pq, hp⟩ ≫
        horizontalFilteredTotalToTotal K k n = _ at hincl
  rw [← Category.assoc, hincl,
    ιTotal_totalToHorizontalFilteredTotal, dite_eq_left hp]
  exact (Category.comp_id _).symm

/-- Explicit split-monomorphism structure on the filtration inclusion. -/
noncomputable def horizontalFilteredTotalToTotalSplitMono (k n : ℕ) :
    SplitMono (horizontalFilteredTotalToTotal K k n) where
  retraction := totalToHorizontalFilteredTotal K k n
  id := horizontalFilteredTotalToTotal_comp_retraction K k n

end HomologicalComplex₂

end


noncomputable section

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasFiniteCoproducts C]
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- The original bounded-coproduct stage maps to the canonical partial total
through its actual inclusion and the canonical retained-cell retraction. -/
def horizontalFilteredTotalPartialTotalHom (p n : ℕ) :
    horizontalFilteredTotalObj K p n ⟶ (K.partialTotal p).X n :=
  horizontalFilteredTotalToTotal K p n ≫ totalToPartialTotal K p n

/-- The comparison retains each original allowed bidegree as its native coordinate. -/
@[reassoc]
theorem horizontalFilteredTotalι_toPartialTotal (p n : ℕ)
    (pq : DownNatHorizontalFilteredFiber n p) :
    horizontalFilteredTotalι K p n pq ≫ horizontalFilteredTotalPartialTotalHom K p n =
      K.partialTotalComponent p ⟨pq.val.val.1, Nat.lt_succ_of_le pq.property⟩
        pq.val.val.2 n pq.val.property := by
  simp only [horizontalFilteredTotalPartialTotalHom, Category.assoc,
    horizontalFilteredTotalι_toTotal_assoc, ιTotal_totalToPartialTotal, dif_pos pq.property]

/-- The two original presentations have the same map into the actual full total. -/
@[reassoc]
theorem horizontalFilteredTotalPartialTotalHom_toTotal (p n : ℕ) :
    horizontalFilteredTotalPartialTotalHom K p n ≫ (K.partialTotalι p).f n =
      horizontalFilteredTotalToTotal K p n := by
  apply Sigma.hom_ext
  intro pq
  rw [← Category.assoc, horizontalFilteredTotalι_toPartialTotal,
    K.partialTotalComponent_comp_partialTotalι, horizontalFilteredTotalι_toTotal]

/-- The original retained-cell projector fixes the canonical partial-total inclusion. -/
theorem partialTotalι_comp_horizontalFilteredTotal_retraction (p n : ℕ) :
    (K.partialTotalι p).f n ≫ totalToHorizontalFilteredTotal K p n ≫
      horizontalFilteredTotalToTotal K p n = (K.partialTotalι p).f n := by
  apply partialTotal_degree_hom_ext K p n
  intro i j hij
  have hi : i.val ≤ p := Nat.le_of_lt_succ i.property
  calc
    _ = (K.partialTotalComponent p i j n hij ≫ (K.partialTotalι p).f n) ≫
        totalToHorizontalFilteredTotal K p n ≫ horizontalFilteredTotalToTotal K p n := by
      simp only [Category.assoc]
    _ = K.ιTotal (ComplexShape.down ℕ) i.val j n hij ≫
        totalToHorizontalFilteredTotal K p n ≫ horizontalFilteredTotalToTotal K p n := by
      rw [K.partialTotalComponent_comp_partialTotalι]
    _ = horizontalFilteredTotalι K p n ⟨⟨(i.val, j), hij⟩, hi⟩ ≫
        horizontalFilteredTotalToTotal K p n := by
      rw [← Category.assoc, ιTotal_totalToHorizontalFilteredTotal, dif_pos hi]
    _ = K.ιTotal (ComplexShape.down ℕ) i.val j n hij :=
      horizontalFilteredTotalι_toTotal K p n ⟨⟨(i.val, j), hij⟩, hi⟩
    _ = K.partialTotalComponent p i j n hij ≫ (K.partialTotalι p).f n :=
      (K.partialTotalComponent_comp_partialTotalι p i j n hij).symm

/-- The original bounded-coproduct stage and the canonical partial total are
isomorphic by their actual inclusions and retained-cell retractions. -/
def horizontalFilteredTotalPartialTotalIso (p n : ℕ) :
    horizontalFilteredTotalObj K p n ≅ (K.partialTotal p).X n where
  hom := horizontalFilteredTotalPartialTotalHom K p n
  inv := (K.partialTotalι p).f n ≫ totalToHorizontalFilteredTotal K p n
  hom_inv_id := by
    rw [← Category.assoc, horizontalFilteredTotalPartialTotalHom_toTotal,
      horizontalFilteredTotalToTotal_comp_retraction]
  inv_hom_id := by
    letI : IsSplitMono ((K.partialTotalι p).f n) :=
      ⟨⟨partialTotalι_f_splitMono K p n⟩⟩
    apply (cancel_mono ((K.partialTotalι p).f n)).1
    calc
      _ = (K.partialTotalι p).f n ≫ totalToHorizontalFilteredTotal K p n ≫
          (horizontalFilteredTotalPartialTotalHom K p n ≫ (K.partialTotalι p).f n) := by
        simp only [Category.assoc]
      _ = (K.partialTotalι p).f n ≫ totalToHorizontalFilteredTotal K p n ≫
          horizontalFilteredTotalToTotal K p n := by
        rw [horizontalFilteredTotalPartialTotalHom_toTotal]
      _ = (K.partialTotalι p).f n :=
        partialTotalι_comp_horizontalFilteredTotal_retraction K p n
      _ = 𝟙 ((K.partialTotal p).X n) ≫ (K.partialTotalι p).f n :=
        (Category.id_comp _).symm

end HomologicalComplex₂

end
