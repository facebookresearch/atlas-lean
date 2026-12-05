/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.FixedLabelAttachments
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Complementary cells in an injective fixed-label attachment comparison

Two attachments over the same root retain an injective map of occurrences
for each original generator. The comparison is the pushout of precisely
the complementary original occurrences. The original root and both old
cofan maps determine the construction; no comparison pushout is assumed.
-/
noncomputable section
@[expose] public section

set_option autoImplicit false
universe u v wK wL wN
open CategoryTheory Limits
namespace HomotopicalAlgebra.FixedLabelAttachments.Complement

variable {C : Type u} [Category.{v} C] {K : Type wK}
  {A B : K → C} (f : ∀ k, A k ⟶ B k)
  {L : K → Type wL} {N : K → Type wN} {X : C}
  (T : Attachment f L X) (U : Attachment f N X)
  (δ : T.point ⟶ U.point) (index : ∀ k, L k → N k)
  (hIndex : ∀ k, Function.Injective (index k))
  (hBoundary : ∀ k a, T.boundaryAt k a = U.boundaryAt k (index k a))
  (hRoot : T.root ≫ δ = U.root)
  (hCell : ∀ k a, T.cellAt k a ≫ δ = U.cellAt k (index k a))

/-- Complementary occurrences keep their actual original generator label. -/
def Extra (k : K) := {a : N k // ¬ ∃ c : L k, index k c = a}

abbrev sourceFamily := fun a : Σ k, Extra index k => A a.1
abbrev targetFamily := fun a : Σ k, Extra index k => B a.1

variable [HasCoproduct (sourceFamily (A := A) index)] [HasCoproduct (targetFamily (B := B) index)]

/-- The boundary of every extra cell is its original boundary followed by the old root. -/
def boundary : (∐ sourceFamily (A := A) index) ⟶ T.point :=
  Sigma.desc (fun a => U.boundaryAt a.1 a.2.1 ≫ T.root)

/-- The extra generating arrow uses the unchanged original generating family. -/
def generating : (∐ sourceFamily (A := A) index) ⟶ (∐ targetFamily (B := B) index) :=
  Limits.Sigma.map (fun a : Σ k, Extra index k => f a.1)

/-- Every extra cell retains its original endpoint map in the larger attachment. -/
def target : (∐ targetFamily (B := B) index) ⟶ U.point :=
  Sigma.desc (fun a => U.cellAt a.1 a.2.1)

include hRoot in
private theorem square :
    boundary (f := f) T U index ≫ δ = generating f index ≫ target (f := f) U index := by
  apply Sigma.hom_ext
  intro a
  rcases a with ⟨k, a⟩
  simp only [boundary, generating, target, Sigma.ι_comp_desc_assoc, Sigma.ι_map_assoc]
  erw [Category.assoc, hRoot, Sigma.ι_comp_desc, U.cellAt_comm]

section UniversalProperty
variable {Z : C} (m : T.point ⟶ Z) (n : (∐ targetFamily (B := B) index) ⟶ Z)
  (h : boundary (f := f) T U index ≫ m = generating f index ≫ n)

include hIndex hBoundary h in
theorem existsCellMap (k : K) (a : N k) :
    ∃ b : B k ⟶ Z,
      f k ≫ b = U.boundaryAt k a ≫ (T.root ≫ m) ∧
      (∀ c : L k, index k c = a → b = T.cellAt k c ≫ m) ∧
      (∀ ha : ¬ ∃ c : L k, index k c = a,
        b = Sigma.ι (targetFamily (B := B) index) ⟨k, ⟨a, ha⟩⟩ ≫ n) := by
  classical
  by_cases ha : ∃ c : L k, index k c = a
  · obtain ⟨c, hc⟩ := ha
    refine ⟨T.cellAt k c ≫ m, ?_, ?_, ?_⟩
    · rw [← Category.assoc, T.cellAt_comm, Category.assoc, hBoundary, hc]
    · intro c' hc'
      have he : c' = c := hIndex k (hc'.trans hc.symm)
      rw [he]
    · intro hn
      exact (hn ⟨c, hc⟩).elim
  · refine ⟨Sigma.ι (targetFamily (B := B) index) ⟨k, ⟨a, ha⟩⟩ ≫ n, ?_, ?_, ?_⟩
    · have he := congrArg
        (fun q => Sigma.ι (sourceFamily (A := A) index) ⟨k, ⟨a, ha⟩⟩ ≫ q) h
      simpa only [boundary, generating, Sigma.ι_comp_desc_assoc,
        Sigma.ι_map_assoc, Category.assoc] using he.symm
    · intro c hc
      exact (ha ⟨c, hc⟩).elim
    · intro ha'
      rfl

def cellMap (k : K) (a : N k) : B k ⟶ Z :=
  (existsCellMap f T U index hIndex hBoundary m n h k a).choose

private theorem cellMap_fac (k : K) (a : N k) :
    f k ≫ cellMap f T U index hIndex hBoundary m n h k a =
      U.boundaryAt k a ≫ (T.root ≫ m) :=
  (existsCellMap f T U index hIndex hBoundary m n h k a).choose_spec.1

private theorem cellMap_old (k : K) (c : L k) :
    cellMap f T U index hIndex hBoundary m n h k (index k c) = T.cellAt k c ≫ m :=
  (existsCellMap f T U index hIndex hBoundary m n h k (index k c)).choose_spec.2.1 c rfl

private theorem cellMap_extra (a : Σ k, Extra index k) :
    cellMap f T U index hIndex hBoundary m n h a.1 a.2.1 =
      Sigma.ι (targetFamily (B := B) index) a ≫ n :=
  (existsCellMap f T U index hIndex hBoundary m n h a.1 a.2.1).choose_spec.2.2 a.2.2

def targetDesc : U.targetCofan.pt ⟶ Z :=
  U.targetIsColimit.desc (Cofan.mk Z (fun a : Σ k, N k =>
    cellMap f T U index hIndex hBoundary m n h a.1 a.2))

private theorem targetDesc_fac (k : K) (a : N k) :
    U.targetCofan.inj ⟨k, a⟩ ≫ targetDesc f T U index hIndex hBoundary m n h =
      cellMap f T U index hIndex hBoundary m n h k a :=
  U.targetIsColimit.fac _ (Discrete.mk ⟨k, a⟩)

theorem targetDesc_square :
    U.boundary ≫ (T.root ≫ m) = U.left ≫ targetDesc f T U index hIndex hBoundary m n h := by
  apply U.sourceIsColimit.hom_ext
  intro a
  obtain ⟨⟨k, a⟩⟩ := a
  change U.sourceCofan.inj ⟨k, a⟩ ≫ (U.boundary ≫ (T.root ≫ m)) =
    U.sourceCofan.inj ⟨k, a⟩ ≫ (U.left ≫ targetDesc f T U index hIndex hBoundary m n h)
  calc
    _ = U.boundaryAt k a ≫ (T.root ≫ m) := (Category.assoc _ _ _).symm
    _ = f k ≫ cellMap f T U index hIndex hBoundary m n h k a :=
      (cellMap_fac f T U index hIndex hBoundary m n h k a).symm
    _ = f k ≫ (U.targetCofan.inj ⟨k, a⟩ ≫
        targetDesc f T U index hIndex hBoundary m n h) :=
      congrArg (fun q => f k ≫ q) (targetDesc_fac f T U index hIndex hBoundary m n h k a).symm
    _ = (f k ≫ U.targetCofan.inj ⟨k, a⟩) ≫
        targetDesc f T U index hIndex hBoundary m n h := (Category.assoc _ _ _).symm
    _ = (U.sourceCofan.inj ⟨k, a⟩ ≫ U.left) ≫
        targetDesc f T U index hIndex hBoundary m n h :=
      congrArg (fun q => q ≫ targetDesc f T U index hIndex hBoundary m n h)
        (U.left_inj k a).symm
    _ = _ := Category.assoc _ _ _

/-- The whole larger attachment descends from the old map and extra-cell maps. -/
def desc : U.point ⟶ Z :=
  U.isPushout.desc (T.root ≫ m) (targetDesc f T U index hIndex hBoundary m n h)
    (targetDesc_square f T U index hIndex hBoundary m n h)

private theorem root_desc : U.root ≫ desc f T U index hIndex hBoundary m n h = T.root ≫ m :=
  U.isPushout.inl_desc _ _ _

private theorem cell_desc (k : K) (a : N k) :
    U.cellAt k a ≫ desc f T U index hIndex hBoundary m n h =
      cellMap f T U index hIndex hBoundary m n h k a := by
  rw [Attachment.cellAt, Category.assoc, desc, U.isPushout.inr_desc]
  exact targetDesc_fac f T U index hIndex hBoundary m n h k a

include hRoot hCell in
/-- The actual old attachment map is preserved by the universal extension. -/
theorem desc_old : δ ≫ desc f T U index hIndex hBoundary m n h = m := by
  apply T.isPushout.hom_ext
  · rw [← Category.assoc, hRoot, root_desc]
  · apply T.targetIsColimit.hom_ext
    intro a
    obtain ⟨⟨k, a⟩⟩ := a
    have hOld : T.cellAt k a ≫ (δ ≫ desc f T U index hIndex hBoundary m n h) =
        T.cellAt k a ≫ m := by
      rw [← Category.assoc, hCell, cell_desc, cellMap_old]
    exact (Category.assoc _ _ _).symm.trans
      (hOld.trans (Category.assoc _ _ _))

/-- The universal extension retains each complementary original occurrence. -/
theorem desc_extra :
    target (f := f) U index ≫ desc f T U index hIndex hBoundary m n h = n := by
  apply Sigma.hom_ext
  intro a
  rw [← Category.assoc, target, Sigma.ι_comp_desc, cell_desc, cellMap_extra]

include hRoot hCell in
/-- Root and all original selected/complementary occurrences determine the whole map. -/
theorem desc_unique (q : U.point ⟶ Z) (hq : δ ≫ q = m)
    (hn : target (f := f) U index ≫ q = n) :
    q = desc f T U index hIndex hBoundary m n h := by
  apply U.isPushout.hom_ext
  · calc
      _ = (T.root ≫ δ) ≫ q := congrArg (fun leg => leg ≫ q) hRoot.symm
      _ = T.root ≫ (δ ≫ q) := Category.assoc _ _ _
      _ = T.root ≫ m := congrArg (fun leg => T.root ≫ leg) hq
      _ = _ := (root_desc f T U index hIndex hBoundary m n h).symm
  · apply U.targetIsColimit.hom_ext
    intro a
    obtain ⟨⟨k, a⟩⟩ := a
    have hCellEq : U.cellAt k a ≫ q =
        U.cellAt k a ≫ desc f T U index hIndex hBoundary m n h := by
      classical
      by_cases ha : ∃ c : L k, index k c = a
      · obtain ⟨c, hc⟩ := ha
        subst a
        calc
          _ = (T.cellAt k c ≫ δ) ≫ q := congrArg (fun leg => leg ≫ q) (hCell k c).symm
          _ = T.cellAt k c ≫ (δ ≫ q) := Category.assoc _ _ _
          _ = T.cellAt k c ≫ m := congrArg (fun leg => T.cellAt k c ≫ leg) hq
          _ = cellMap f T U index hIndex hBoundary m n h k (index k c) :=
            (cellMap_old f T U index hIndex hBoundary m n h k c).symm
          _ = _ := (cell_desc f T U index hIndex hBoundary m n h k (index k c)).symm
      · have he := congrArg
          (fun r => Sigma.ι (targetFamily (B := B) index) ⟨k, ⟨a, ha⟩⟩ ≫ r) hn
        rw [← Category.assoc, target, Sigma.ι_comp_desc] at he
        rw [he, cell_desc]
        exact (cellMap_extra f T U index hIndex hBoundary m n h ⟨k, ⟨a, ha⟩⟩).symm
    exact (Category.assoc _ _ _).symm.trans
      (hCellEq.trans (Category.assoc _ _ _))

end UniversalProperty

include hIndex hBoundary hRoot hCell in
/-- The comparison is the original generating-cell pushout for exactly the complementary labels. -/
theorem isPushout :
    IsPushout (boundary (f := f) T U index) (generating f index) δ (target (f := f) U index) := by
  let w := square f T U δ index hRoot
  refine IsPushout.of_isColimit
    (c := PushoutCocone.mk δ (target (f := f) U index) w) ?_
  refine PushoutCocone.IsColimit.mk w
    (fun s => desc f T U index hIndex hBoundary s.inl s.inr s.condition) ?_ ?_ ?_
  · intro s
    exact desc_old f T U δ index hIndex hBoundary hRoot hCell s.inl s.inr s.condition
  · intro s
    exact desc_extra f T U index hIndex hBoundary s.inl s.inr s.condition
  · intro s q hq hn
    exact desc_unique f T U δ index hIndex hBoundary hRoot hCell
      s.inl s.inr s.condition q hq hn

include hIndex hBoundary hRoot hCell in
/-- The comparison attaches precisely the complementary original generating cells. -/
def attachment : Attachment f (Extra index) T.point where
  point := U.point
  sourceCofan := Cofan.mk (∐ sourceFamily (A := A) index) (Sigma.ι (sourceFamily (A := A) index))
  targetCofan := Cofan.mk (∐ targetFamily (B := B) index) (Sigma.ι (targetFamily (B := B) index))
  sourceIsColimit := coproductIsCoproduct _
  targetIsColimit := coproductIsCoproduct _
  boundary := boundary (f := f) T U index
  left := generating f index
  left_inj _k _a := Sigma.ι_map _ _
  root := δ
  target := target (f := f) U index
  isPushout := isPushout f T U δ index hIndex hBoundary hRoot hCell

end HomotopicalAlgebra.FixedLabelAttachments.Complement
