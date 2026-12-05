/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.ModelCategory.CofibrantlyGenerated
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Fixed-label attachment comparisons

The actual source and target cofans, their full universal properties, and
the actual pushout present a family of attachments with unchanged original
generator labels. An injective map of occurrences and an original root
cofibration determine an original cofibration of the whole attachment
points. This also applies to partial occurrence cofans obtained as actual
colimits of earlier terminal small-object steps.
-/


@[expose] public section

set_option autoImplicit false
noncomputable section
universe wK wL wN u v

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.FixedLabelAttachments

variable {C : Type u} [Category.{v} C]
  {K : Type wK} {A B : K → C} (f : ∀ k, A k ⟶ B k)

/-- The complete actual cofan and pushout data of a fixed-generator attachment. -/
structure Attachment (L : K → Type wL) (X : C) where
  /-- The actual attachment endpoint. -/
  point : C
  /-- The full source cofan retains every original occurrence. -/
  sourceCofan : Cofan (fun a : Σ k : K, L k => A a.1)
  /-- The full target cofan retains the same original occurrences. -/
  targetCofan : Cofan (fun a : Σ k : K, L k => B a.1)
  /-- The actual source-cofan universal property. -/
  sourceIsColimit : IsColimit sourceCofan
  /-- The actual target-cofan universal property. -/
  targetIsColimit : IsColimit targetCofan
  /-- The original boundary map into the unchanged root. -/
  boundary : sourceCofan.pt ⟶ X
  /-- The original coproduct of the unchanged generating arrows. -/
  left : sourceCofan.pt ⟶ targetCofan.pt
  /-- Each occurrence retains its actual original generating arrow. -/
  left_inj (k : K) (a : L k) :
    sourceCofan.inj ⟨k, a⟩ ≫ left = f k ≫ targetCofan.inj ⟨k, a⟩
  /-- The original root inclusion into the actual attachment endpoint. -/
  root : X ⟶ point
  /-- The original target-cofan map into the actual attachment endpoint. -/
  target : targetCofan.pt ⟶ point
  /-- The full original pushout universal property. -/
  isPushout : IsPushout boundary left root target

namespace Attachment

variable {f} {L : K → Type wL} {X : C} (T : Attachment f L X)

/-- The actual boundary of an unchanged fixed-label cell occurrence. -/
def boundaryAt (k : K) (a : L k) : A k ⟶ X := T.sourceCofan.inj ⟨k, a⟩ ≫ T.boundary

/-- The actual target map of an unchanged fixed-label cell occurrence. -/
def cellAt (k : K) (a : L k) : B k ⟶ T.point := T.targetCofan.inj ⟨k, a⟩ ≫ T.target

/-- Each actual original cell retains the unchanged boundary equation. -/
theorem cellAt_comm (k : K) (a : L k) : f k ≫ T.cellAt k a = T.boundaryAt k a ≫ T.root := by
  dsimp only [cellAt, boundaryAt]
  rw [← Category.assoc, ← T.left_inj, Category.assoc, ← T.isPushout.w]
  exact (Category.assoc _ _ _).symm

end Attachment

section Comparison

variable [ModelCategory C]
  {L : K → Type wL} {N : K → Type wN} {X Y : C}
  (T : Attachment f L X) (U : Attachment f N Y)
  (g : X ⟶ Y) (δ : T.point ⟶ U.point)
  (indexMap : ∀ k, L k → N k)
  (hIndex : ∀ k, Function.Injective (indexMap k))
  (hBoundary : ∀ k a, T.boundaryAt k a ≫ g = U.boundaryAt k (indexMap k a))
  (hRoot : T.root ≫ δ = g ≫ U.root)
  (hCell : ∀ k a, T.cellAt k a ≫ δ = U.cellAt k (indexMap k a))
  (hGen : ∀ k, cofibrations C (f k))

section CellLifts

variable {E D : C} (p : E ⟶ D) (hp : trivialFibrations C p)
  (α : T.point ⟶ E) (β : U.point ⟶ D) (sq : CommSq α δ p β)
  (m : Y ⟶ E) (hm : g ≫ m = T.root ≫ α) (hmp : m ≫ p = U.root ≫ β)

include hIndex hBoundary hCell hGen hp sq hm hmp in
private theorem existsCellMap (k : K) (a : N k) :
    ∃ l : B k ⟶ E,
      f k ≫ l = U.boundaryAt k a ≫ m ∧ l ≫ p = U.cellAt k a ≫ β ∧
        ∀ (c : L k), indexMap k c = a → T.cellAt k c ≫ α = l := by
  by_cases ha : ∃ c : L k, indexMap k c = a
  · obtain ⟨c, hc⟩ := ha
    refine ⟨T.cellAt k c ≫ α, ?_, ?_, ?_⟩
    · rw [← Category.assoc, T.cellAt_comm, Category.assoc, ← hm,
        ← Category.assoc, hBoundary, hc]
    · rw [Category.assoc, sq.w, ← Category.assoc, hCell, hc]
    · intro c' hc'
      have h : c' = c := hIndex k (hc'.trans hc.symm)
      rw [h]
  · let _ : HasLiftingProperty (f k) p := hasLiftingProperty_of_wfs _ _ (hGen k) hp
    let z : CommSq (U.boundaryAt k a ≫ m) (f k) p (U.cellAt k a ≫ β) :=
      ⟨by rw [Category.assoc, hmp, ← Category.assoc, ← U.cellAt_comm, Category.assoc]⟩
    refine ⟨z.lift, z.fac_left, z.fac_right, ?_⟩
    intro c hc
    exact (ha ⟨c, hc⟩).elim

end CellLifts

include hIndex hBoundary hRoot hCell hGen in
/-- The actual original root lift and unchanged old-cell maps
prescribe the entire comparison lift. -/
theorem comparison_hasLiftingProperty (hg : cofibrations C g)
    {E D : C} (p : E ⟶ D) (hp : trivialFibrations C p) : HasLiftingProperty δ p := by
  let _ : HasLiftingProperty g p := hasLiftingProperty_of_wfs _ _ hg hp
  refine ⟨fun {α} {β} sq => ?_⟩
  let rootSq : CommSq (T.root ≫ α) g p (U.root ≫ β) :=
    ⟨by rw [Category.assoc, sq.w, ← Category.assoc, hRoot, Category.assoc]⟩
  let m := rootSq.lift
  have hm : g ≫ m = T.root ≫ α := rootSq.fac_left
  have hmp : m ≫ p = U.root ≫ β := rootSq.fac_right
  let cells (k : K) (a : N k) : B k ⟶ E :=
    (existsCellMap f T U g δ indexMap hIndex hBoundary hCell hGen p hp α β sq m hm hmp k a).choose
  have hc (k : K) (a : N k) :=
    (existsCellMap f T U g δ indexMap hIndex hBoundary hCell hGen p hp α β sq m hm
      hmp k a).choose_spec
  let n : U.targetCofan.pt ⟶ E := U.targetIsColimit.desc
    (Cofan.mk E (fun a : Σ k : K, N k => cells a.1 a.2))
  have hn (k : K) (a : N k) : U.targetCofan.inj ⟨k, a⟩ ≫ n = cells k a :=
    U.targetIsColimit.fac _ ⟨k, a⟩
  have hmn : U.boundary ≫ m = U.left ≫ n := by
    apply U.sourceIsColimit.hom_ext
    rintro ⟨⟨k, a⟩⟩
    change U.sourceCofan.inj ⟨k, a⟩ ≫ (U.boundary ≫ m) =
      U.sourceCofan.inj ⟨k, a⟩ ≫ (U.left ≫ n)
    calc
      U.sourceCofan.inj ⟨k, a⟩ ≫ (U.boundary ≫ m) =
          (U.sourceCofan.inj ⟨k, a⟩ ≫ U.boundary) ≫ m := (Category.assoc _ _ _).symm
      _ = U.boundaryAt k a ≫ m := rfl
      _ = f k ≫ cells k a := (hc k a).1.symm
      _ = f k ≫ (U.targetCofan.inj ⟨k, a⟩ ≫ n) := congrArg (fun z => f k ≫ z) (hn k a).symm
      _ = (f k ≫ U.targetCofan.inj ⟨k, a⟩) ≫ n := (Category.assoc _ _ _).symm
      _ = (U.sourceCofan.inj ⟨k, a⟩ ≫ U.left) ≫ n := congrArg (fun z => z ≫ n) (U.left_inj k a).symm
      _ = U.sourceCofan.inj ⟨k, a⟩ ≫ (U.left ≫ n) := Category.assoc _ _ _
  let l := U.isPushout.desc m n hmn
  have hlroot : U.root ≫ l = m := U.isPushout.inl_desc _ _ _
  have hlcell (k : K) (a : N k) : U.cellAt k a ≫ l = cells k a := by
    dsimp only [Attachment.cellAt]
    rw [Category.assoc, U.isPushout.inr_desc, hn]
  have hlp : l ≫ p = β := by
    apply U.isPushout.hom_ext
    · rw [← Category.assoc, hlroot]
      exact hmp
    · apply U.targetIsColimit.hom_ext
      rintro ⟨⟨k, a⟩⟩
      change U.targetCofan.inj ⟨k, a⟩ ≫ (U.target ≫ (l ≫ p)) =
        U.targetCofan.inj ⟨k, a⟩ ≫ (U.target ≫ β)
      calc
        U.targetCofan.inj ⟨k, a⟩ ≫ (U.target ≫ (l ≫ p)) =
            U.cellAt k a ≫ (l ≫ p) := (Category.assoc _ _ _).symm
        _ = (U.cellAt k a ≫ l) ≫ p := (Category.assoc _ _ _).symm
        _ = cells k a ≫ p := congrArg (fun z => z ≫ p) (hlcell k a)
        _ = U.cellAt k a ≫ β := (hc k a).2.1
        _ = U.targetCofan.inj ⟨k, a⟩ ≫ (U.target ≫ β) := Category.assoc _ _ _
  have hδl : δ ≫ l = α := by
    apply T.isPushout.hom_ext
    · rw [← Category.assoc, hRoot, Category.assoc, hlroot]
      exact hm
    · apply T.targetIsColimit.hom_ext
      rintro ⟨⟨k, a⟩⟩
      change T.targetCofan.inj ⟨k, a⟩ ≫ (T.target ≫ (δ ≫ l)) =
        T.targetCofan.inj ⟨k, a⟩ ≫ (T.target ≫ α)
      calc
        T.targetCofan.inj ⟨k, a⟩ ≫ (T.target ≫ (δ ≫ l)) =
            T.cellAt k a ≫ (δ ≫ l) := (Category.assoc _ _ _).symm
        _ = (T.cellAt k a ≫ δ) ≫ l := (Category.assoc _ _ _).symm
        _ = U.cellAt k (indexMap k a) ≫ l := congrArg (fun z => z ≫ l) (hCell k a)
        _ = cells k (indexMap k a) := hlcell k (indexMap k a)
        _ = T.cellAt k a ≫ α := ((hc k (indexMap k a)).2.2 a rfl).symm
        _ = T.targetCofan.inj ⟨k, a⟩ ≫ (T.target ≫ α) := Category.assoc _ _ _
  exact CommSq.HasLift.mk' { l := l, fac_left := hδl, fac_right := hlp }

include hIndex hBoundary hRoot hCell hGen in
/-- An actual injective fixed-label attachment comparison over an original root
cofibration is an original
  cofibration. -/
theorem comparison_cofibration (hg : cofibrations C g) : cofibrations C δ := by
  rw [← trivialFibrations_llp]
  intro E D p hp
  exact comparison_hasLiftingProperty f T U g δ indexMap hIndex hBoundary hRoot hCell hGen hg p hp

end Comparison

end HomotopicalAlgebra.FixedLabelAttachments
