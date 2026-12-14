/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public meta import Mathlib.Tactic.Abel

/-!
# Homotopies between connecting maps from degreewise splittings

Let S be a short complex of integer-indexed cochain complexes in a
preadditive category. Two degreewise splittings give the native connecting
maps from S.X₃ to S.X₁[1]. Their difference is the boundary of the explicit
degree-zero cochain σ.s ≫ τ.r. Shifting that cochain, with a minus sign,
constructs a homotopy between the two connecting maps.

In an abelian coefficient category, an actual short exact row with raw
degreewise sections admits the native splittings Splitting.ofExactOfSection.
In particular this applies to a short exact cochain Roos row. No compatibility
of those sections with the differentials or supplied homotopy is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex

universe u v

namespace CochainComplex

open HomComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  (S : ShortComplex (CochainComplex C ℤ))
  (σ τ : ∀ n, (S.map (eval C (.up ℤ) n)).Splitting)

/-- The difference of the two graded sections is measured in S.X₁ by σ.s ≫ τ.r. -/
def sectionDifferenceCochain : Cochain S.X₃ S.X₁ 0 :=
  Cochain.ofHoms (fun n => (σ n).s ≫ (τ n).r)

private theorem section_difference (n : ℤ) :
    (σ n).s - (τ n).s = ((σ n).s ≫ (τ n).r) ≫ S.f.f n := by
  have hr : (τ n).r ≫ S.f.f n = 𝟙 _ - S.g.f n ≫ (τ n).s := (τ n).r_f
  have hs : (σ n).s ≫ S.g.f n = 𝟙 _ := (σ n).s_g
  dsimp [ShortComplex.map, HomologicalComplex.eval] at hr hs ⊢
  rw [Category.assoc, hr, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc, hs, Category.id_comp]

private theorem retraction_difference (n : ℤ) :
    (σ n).r - (τ n).r = -(S.g.f n ≫ ((σ n).s ≫ (τ n).r)) := by
  letI : Mono (S.f.f n) := (σ n).mono_f
  have hrσ : (σ n).r ≫ S.f.f n = 𝟙 _ - S.g.f n ≫ (σ n).s := (σ n).r_f
  have hrτ : (τ n).r ≫ S.f.f n = 𝟙 _ - S.g.f n ≫ (τ n).s := (τ n).r_f
  dsimp [ShortComplex.map, HomologicalComplex.eval] at hrσ hrτ ⊢
  apply (cancel_mono (S.f.f n)).1
  rw [Preadditive.sub_comp, hrσ, hrτ, Preadditive.neg_comp, Category.assoc,
    ← section_difference S σ τ n, Preadditive.comp_sub]
  abel

/-- The native degree-one connecting cocycles differ by the boundary of σ.s ≫ τ.r
in each consecutive degree. -/
theorem connecting_difference_component (n : ℤ) :
    (σ n).s ≫ S.X₂.d n (n + 1) ≫ (σ (n + 1)).r -
        (τ n).s ≫ S.X₂.d n (n + 1) ≫ (τ (n + 1)).r =
      (((σ n).s ≫ (τ n).r) ≫ S.X₁.d n (n + 1) :
        S.X₃.X n ⟶ S.X₁.X (n + 1)) -
      (S.X₃.d n (n + 1) ≫ ((σ (n + 1)).s ≫ (τ (n + 1)).r) :
        S.X₃.X n ⟶ S.X₁.X (n + 1)) := by
  dsimp [ShortComplex.map, HomologicalComplex.eval] at σ τ ⊢
  have hr :
      (σ (n + 1)).r =
        (τ (n + 1)).r -
          S.g.f (n + 1) ≫ ((σ (n + 1)).s ≫ (τ (n + 1)).r) := by
    calc
      (σ (n + 1)).r =
          ((σ (n + 1)).r - (τ (n + 1)).r) + (τ (n + 1)).r :=
        (sub_add_cancel _ _).symm
      _ = -(S.g.f (n + 1) ≫
          ((σ (n + 1)).s ≫ (τ (n + 1)).r)) + (τ (n + 1)).r :=
        congrArg (fun a => a + (τ (n + 1)).r)
          (retraction_difference S σ τ (n + 1))
      _ = _ := by abel
  have hf :
      S.f.f n ≫ S.X₂.d n (n + 1) =
        S.X₁.d n (n + 1) ≫ S.f.f (n + 1) := S.f.comm n (n + 1)
  have hg :
      S.X₂.d n (n + 1) ≫ S.g.f (n + 1) =
        S.g.f n ≫ S.X₃.d n (n + 1) := (S.g.comm n (n + 1)).symm
  have hfr : S.f.f (n + 1) ≫ (τ (n + 1)).r = 𝟙 _ := (τ (n + 1)).f_r
  have hsg : (σ n).s ≫ S.g.f n = 𝟙 _ := (σ n).s_g
  calc
    _ = ((σ n).s - (τ n).s) ≫ S.X₂.d n (n + 1) ≫ (τ (n + 1)).r -
        (σ n).s ≫ S.X₂.d n (n + 1) ≫ S.g.f (n + 1) ≫
          ((σ (n + 1)).s ≫ (τ (n + 1)).r) := by
      rw [hr]
      simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc]
      abel
    _ = ((σ n).s ≫ (τ n).r) ≫ S.f.f n ≫ S.X₂.d n (n + 1) ≫
          (τ (n + 1)).r -
        (σ n).s ≫ S.g.f n ≫ S.X₃.d n (n + 1) ≫
          ((σ (n + 1)).s ≫ (τ (n + 1)).r) := by
      rw [section_difference S σ τ n, reassoc_of% hg] <;>
        simp only [Category.assoc]
    _ = _ := by
      rw [reassoc_of% hf, hfr, Category.comp_id, reassoc_of% hsg,
        Category.id_comp]

/-- The two native connecting cocycles differ by an explicit degree-zero boundary. -/
theorem connectingCocycle_difference :
    (cocycleOfDegreewiseSplit S σ : Cochain S.X₃ S.X₁ 1) -
        (cocycleOfDegreewiseSplit S τ : Cochain S.X₃ S.X₁ 1) =
      δ 0 1 (sectionDifferenceCochain S σ τ) := by
  ext n q h
  obtain rfl : q = n + 1 := h.symm
  change (σ n).s ≫ S.X₂.d n (n + 1) ≫ (σ (n + 1)).r -
      (τ n).s ≫ S.X₂.d n (n + 1) ≫ (τ (n + 1)).r =
    (δ 0 1 (sectionDifferenceCochain S σ τ)).v n (n + 1) rfl
  rw [δ_zero_cochain_v]
  simpa only [sectionDifferenceCochain, Cochain.ofHoms_v] using
    connecting_difference_component S σ τ n

private theorem cochain_of_homOfDegreewiseSplit
    (ρ : ∀ n, (S.map (eval C (.up ℤ) n)).Splitting) :
    Cochain.ofHom (homOfDegreewiseSplit S ρ) =
      (cocycleOfDegreewiseSplit S ρ : Cochain S.X₃ S.X₁ 1).rightShift 1 0
        (zero_add 1) := by
  change ((Cocycle.equivHom S.X₃ (S.X₁⟦(1 : ℤ)⟧))
    ((Cocycle.equivHom S.X₃ (S.X₁⟦(1 : ℤ)⟧)).symm
      ((cocycleOfDegreewiseSplit S ρ).rightShift 1 0 (zero_add 1)))).1 = _
  exact congrArg Subtype.val
    ((Cocycle.equivHom S.X₃ (S.X₁⟦(1 : ℤ)⟧)).apply_symm_apply _)

/-- After shifting the target by one, the negative shifted section-difference
cochain has boundary equal to the difference of the native connecting maps. -/
theorem connectingHomotopyCochain_boundary :
    δ (-1) 0
        (-((sectionDifferenceCochain S σ τ).rightShift 1 (-1) (neg_add_cancel 1))) =
      Cochain.ofHom (homOfDegreewiseSplit S σ) -
        Cochain.ofHom (homOfDegreewiseSplit S τ) := by
  rw [δ_neg,
    Cochain.δ_rightShift (sectionDifferenceCochain S σ τ) 1 (-1) 0
      (neg_add_cancel 1) 1 (zero_add 1)]
  simp only [Int.negOnePow_one, Units.neg_smul, one_smul, neg_neg]
  rw [← connectingCocycle_difference S σ τ]
  simp only [sub_eq_add_neg, Cochain.rightShift_add, Cochain.rightShift_neg,
    cochain_of_homOfDegreewiseSplit S]

/-- Two degreewise splittings give homotopic native connecting maps.
The homotopy is constructed from the negative shifted cochain σ.s ≫ τ.r. -/
def connectingMapChoiceHomotopy :
    _root_.Homotopy (homOfDegreewiseSplit S σ)
      (homOfDegreewiseSplit S τ) :=
  (Cochain.equivHomotopy _ _).symm
    ⟨-((sectionDifferenceCochain S σ τ).rightShift 1 (-1) (neg_add_cancel 1)), by
      rw [connectingHomotopyCochain_boundary S σ τ, sub_add_cancel]⟩

end CochainComplex
