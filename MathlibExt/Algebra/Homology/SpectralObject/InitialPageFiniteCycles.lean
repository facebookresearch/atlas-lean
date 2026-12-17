/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.InitialCyclePullback
public import MathlibExt.Algebra.Homology.SpectralSequence.InitialPageTower
public import MathlibExt.Algebra.Homology.SpectralSequence.DecreasingCohomologicalCore

/-!
# Finite cycles of the decreasing cohomological sequence

Let X be a spectral object on the extended integers in an abelian category.
At bidegree (p,q), the recursive initial-page cycles are the cycles of X
over the enlarged left interval. The comparison preserves the inclusion
into page one and the projection to the current page. Its recursive step
is the pullback of the cycle-to-page maps for adjacent left intervals.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.SpectralSequence HomologicalComplex

universe u v

namespace CategoryTheory.Abelian.SpectralObject

variable {D : Type u} [Category.{v} D] [Abelian D] (X : SpectralObject D EInt)

namespace InitialPageFiniteCycles

private abbrev R (k : ℕ) : ℤ := 1 + (k : ℤ)
private abbrev N (p q : ℤ) : ℤ := p + q
private abbrev M₁ (p : ℤ) : EInt := ((-p - 1 : ℤ) : EInt)
private abbrev M₂ (p : ℤ) : EInt := ((-p : ℤ) : EInt)

/-- The normalized left cut agrees with the cohomological page recipe, including its initial cut. -/
def cycleLeftIndex (p : ℤ) : ℕ → EInt
  | 0 => ((-p - 1 : ℤ) : EInt)
  | k + 1 => ((-p - 1 - ((k + 1 : ℕ) : ℤ) : ℤ) : EInt)

/-- The normalized right cut is the middle endpoint at the initial page. -/
def boundaryRightIndex (p : ℤ) : ℕ → EInt
  | 0 => ((-p : ℤ) : EInt)
  | k + 1 => ((-p + ((k + 1 : ℕ) : ℤ) : ℤ) : EInt)

private theorem leftIndex_formula (p : ℤ) (k : ℕ) :
    cycleLeftIndex p k = ((-p - 1 - (k : ℤ) : ℤ) : EInt) := by
  cases k <;> simp only [cycleLeftIndex, Nat.cast_zero, sub_zero]

private theorem rightIndex_formula (p : ℤ) (k : ℕ) :
    boundaryRightIndex p k = ((-p + (k : ℤ) : ℤ) : EInt) := by
  cases k <;> simp only [boundaryRightIndex, Nat.cast_zero, add_zero]

/-- The left interval of the finite cycle object. -/
def cycleLeftArrow (p : ℤ) (k : ℕ) : cycleLeftIndex p k ⟶ ((-p - 1 : ℤ) : EInt) :=
  homOfLE (by rw [leftIndex_formula]; simp; omega)

/-- The fixed one-layer interval. -/
def middleArrow (p : ℤ) : ((-p - 1 : ℤ) : EInt) ⟶ ((-p : ℤ) : EInt) :=
  homOfLE (by simp)

/-- The incoming-boundary interval on the current page. -/
def boundaryRightArrow (p : ℤ) (k : ℕ) :
    ((-p : ℤ) : EInt) ⟶ boundaryRightIndex p k :=
  homOfLE (by rw [rightIndex_formula]; simp; omega)

private def leftStep (p : ℤ) (k : ℕ) : cycleLeftIndex p (k + 1) ⟶ cycleLeftIndex p k :=
  homOfLE (by rw [leftIndex_formula, leftIndex_formula]; simp; omega)

private def rightStep (p : ℤ) (k : ℕ) :
    boundaryRightIndex p k ⟶ boundaryRightIndex p (k + 1) :=
  homOfLE (by rw [rightIndex_formula, rightIndex_formula]; simp; omega)

private theorem hL (p q : ℤ) (k : ℕ) :
    cycleLeftIndex p k = coreE₁DecreasingCohomological.i₀ (R k) (p, q) := by
  rw [leftIndex_formula]
  dsimp [coreE₁DecreasingCohomological, R]
  congr 1
  omega

private theorem hR (p q : ℤ) (k : ℕ) :
    boundaryRightIndex p k = coreE₁DecreasingCohomological.i₃ (R k) (p, q) := by
  rw [rightIndex_formula]
  dsimp [coreE₁DecreasingCohomological, R]
  congr 1
  omega

local notation "S" => X.spectralSequence coreE₁DecreasingCohomological

private def pageIso (p q : ℤ) (k : ℕ) :
    (S.page (R k) (by dsimp [R]; omega)).X (p, q) ≅
      X.E (cycleLeftArrow p k) (middleArrow p) (boundaryRightArrow p k)
        (N p q - 1) (N p q) (N p q + 1) (by omega) (by omega) :=
  X.spectralSequencePageXIso coreE₁DecreasingCohomological (R k)
    (by dsimp [R]; omega) (p, q) (cycleLeftIndex p k) (M₁ p) (M₂ p)
    (boundaryRightIndex p k) (hL p q k) rfl rfl (hR p q k)
    (N p q - 1) (N p q) (N p q + 1) rfl (by omega) (by omega)

private def firstIso (p q : ℤ) : (S.page 1 le_rfl).X (p, q) ≅
    (X.H (N p q)).obj (mk₁ (middleArrow p)) :=
  X.spectralSequenceFirstPageXIso coreE₁DecreasingCohomological (p, q)
    (M₁ p) (M₂ p) rfl rfl (N p q) rfl

private def leftMap (p q : ℤ) (k : ℕ) :
    X.E (cycleLeftArrow p (k + 1)) (middleArrow p) (boundaryRightArrow p k)
        (N p q - 1) (N p q) (N p q + 1) (by omega) (by omega) ⟶
      X.E (cycleLeftArrow p k) (middleArrow p) (boundaryRightArrow p k)
        (N p q - 1) (N p q) (N p q + 1) (by omega) (by omega) :=
  X.map _ _ _ _ _ _
    (fourδ₁Toδ₀ (leftStep p k) (cycleLeftArrow p k) (middleArrow p)
      (boundaryRightArrow p k) (cycleLeftArrow p (k + 1)) (Subsingleton.elim _ _))
    (N p q - 1) (N p q) (N p q + 1) (by omega) (by omega)

private def rightMap (p q : ℤ) (k : ℕ) :
    X.E (cycleLeftArrow p (k + 1)) (middleArrow p) (boundaryRightArrow p k)
        (N p q - 1) (N p q) (N p q + 1) (by omega) (by omega) ⟶
      X.E (cycleLeftArrow p (k + 1)) (middleArrow p) (boundaryRightArrow p (k + 1))
        (N p q - 1) (N p q) (N p q + 1) (by omega) (by omega) :=
  X.map _ _ _ _ _ _
    (fourδ₄Toδ₃ (cycleLeftArrow p (k + 1)) (middleArrow p) (boundaryRightArrow p k)
      (rightStep p k) (boundaryRightArrow p (k + 1)) (Subsingleton.elim _ _))
    (N p q - 1) (N p q) (N p q + 1) (by omega) (by omega)

private abbrev previous (p q : ℤ) (k : ℕ) := (p - R k, q + R k - 1)
private abbrev following (p q : ℤ) (k : ℕ) := (p + R k, q + 1 - R k)

private theorem prev_eq (p q : ℤ) (k : ℕ) :
    (ComplexShape.up' ((R k, 1 - R k) : ℤ × ℤ)).prev (p, q) = previous p q k := by
  apply ComplexShape.prev_eq'
  change (p - R k, q + R k - 1) + (R k, 1 - R k) = (p, q)
  ext <;> dsimp <;> omega

private theorem next_eq (p q : ℤ) (k : ℕ) :
    (ComplexShape.up' ((R k, 1 - R k) : ℤ × ℤ)).next (p, q) = following p q k := by
  apply ComplexShape.next_eq'
  change (p, q) + (R k, 1 - R k) = (p + R k, q + 1 - R k)
  ext <;> dsimp <;> omega

private abbrev pageData (p q : ℤ) (k : ℕ) :=
  X.spectralSequenceHomologyData coreE₁DecreasingCohomological (R k) (R (k + 1))
    (by dsimp [R]; omega) (by dsimp [R]; omega)
    (previous p q k) (p, q) (following p q k) (prev_eq p q k) (next_eq p q k)
    (cycleLeftIndex p (k + 1)) (cycleLeftIndex p k) (M₁ p) (M₂ p)
    (boundaryRightIndex p k) (boundaryRightIndex p (k + 1))
    (hL p q (k + 1)) (hL p q k) rfl rfl (hR p q k) (hR p q (k + 1))
    (N p q - 1) (N p q) (N p q + 1) rfl (by omega) (by omega)

private def pageCyclesIso (p q : ℤ) (k : ℕ) :
    (S.page (R k) (by dsimp [R]; omega)).cycles (p, q) ≅
      X.E (cycleLeftArrow p (k + 1)) (middleArrow p) (boundaryRightArrow p k)
        (N p q - 1) (N p q) (N p q + 1) (by omega) (by omega) :=
  (S.page (R k) (by dsimp [R]; omega)).cyclesIsoSc'
      (previous p q k) (p, q) (following p q k) (prev_eq p q k) (next_eq p q k) ≪≫
    (pageData X p q k).left.cyclesIso

private theorem pageData_i (p q : ℤ) (k : ℕ) :
    (pageData X p q k).left.i = leftMap X p q k ≫ (pageIso X p q k).inv := rfl

private theorem pageData_π (p q : ℤ) (k : ℕ) :
    (pageData X p q k).left.π = rightMap X p q k := rfl

private theorem pageCyclesIso_i (p q : ℤ) (k : ℕ) :
    (pageCyclesIso X p q k).hom ≫ leftMap X p q k ≫ (pageIso X p q k).inv =
      (S.page (R k) (by dsimp [R]; omega)).iCycles (p, q) := by
  rw [pageCyclesIso, Iso.trans_hom, Category.assoc, ← pageData_i,
    ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i,
    HomologicalComplex.cyclesIsoSc'_hom_iCycles]

private theorem pageCyclesIso_projection (p q : ℤ) (k : ℕ) :
    (pageCyclesIso X p q k).hom ≫ rightMap X p q k ≫ (pageIso X p q (k + 1)).inv =
      (S.page (R k) (by dsimp [R]; omega)).homologyπ (p, q) ≫
        (S.iso (R k) (R (k + 1)) (p, q) (by dsimp [R]; omega)
          (by dsimp [R]; omega)).hom := by
  let hd := pageData X p q k
  let K := S.page (R k) (by dsimp [R]; omega)
  let e := K.homologyIsoSc' (previous p q k) (p, q) (following p q k)
    (prev_eq p q k) (next_eq p q k)
  have hs : S.iso (R k) (R (k + 1)) (p, q) (by dsimp [R]; omega)
      (by dsimp [R]; omega) = e ≪≫ hd.left.homologyIso ≪≫ (pageIso X p q (k + 1)).symm :=
    X.spectralSequence_iso coreE₁DecreasingCohomological (R k) (R (k + 1))
      (by dsimp [R]; omega) (by dsimp [R]; omega)
      (previous p q k) (p, q) (following p q k) (prev_eq p q k) (next_eq p q k)
      (cycleLeftIndex p (k + 1)) (cycleLeftIndex p k) (M₁ p) (M₂ p)
      (boundaryRightIndex p k) (boundaryRightIndex p (k + 1))
      (hL p q (k + 1)) (hL p q k) rfl rfl (hR p q k) (hR p q (k + 1))
      (N p q - 1) (N p q) (N p q + 1) rfl (by omega) (by omega)
  have hc : ((K.sc' (previous p q k) (p, q) (following p q k)).homologyπ) ≫
      hd.left.homologyIso.hom = hd.left.cyclesIso.hom ≫ hd.left.π := by
    apply (cancel_mono hd.left.homologyIso.inv).1
    simp only [Category.assoc, ShortComplex.LeftHomologyData.π_comp_homologyIso_inv,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  have hc' := congrArg (fun t => t ≫ (pageIso X p q (k + 1)).inv) hc
  symm
  calc
    _ = (K.cyclesIsoSc' (previous p q k) (p, q) (following p q k)
          (prev_eq p q k) (next_eq p q k)).hom ≫
        ((K.sc' (previous p q k) (p, q) (following p q k)).homologyπ ≫
          hd.left.homologyIso.hom ≫ (pageIso X p q (k + 1)).inv) := by
      rw [hs]
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
        HomologicalComplex.π_homologyIsoSc'_hom_assoc]
    _ = (K.cyclesIsoSc' (previous p q k) (p, q) (following p q k)
          (prev_eq p q k) (next_eq p q k)).hom ≫
        (hd.left.cyclesIso.hom ≫ hd.left.π ≫ (pageIso X p q (k + 1)).inv) := by
      rw [show (K.sc' (previous p q k) (p, q) (following p q k)).homologyπ ≫
          hd.left.homologyIso.hom ≫ (pageIso X p q (k + 1)).inv = _ from
        (by simpa only [Category.assoc] using hc')]
    _ = _ := by
      simp only [pageCyclesIso, Iso.trans_hom, Category.assoc, hd, pageData_π]

private def model (p q : ℤ) (k : ℕ) : InitialPageStage S (p, q) k where
  obj := X.cycles (cycleLeftArrow p k) (middleArrow p) (N p q)
  incl := X.iCycles (cycleLeftArrow p k) (middleArrow p) (N p q) ≫ (firstIso X p q).inv
  mono_incl := by infer_instance
  proj := X.πE (cycleLeftArrow p k) (middleArrow p) (boundaryRightArrow p k)
      (N p q - 1) (N p q) (N p q + 1) (by omega) (by omega) ≫
    (pageIso X p q k).inv

private theorem initial_iCycles_hom (p q : ℤ) :
    X.iCycles (cycleLeftArrow p 0) (middleArrow p) (N p q) =
      (X.cyclesIsoH (middleArrow p) (N p q) (N p q + 1) (by omega)).hom := by
  let e := X.cyclesIsoH (middleArrow p) (N p q) (N p q + 1) (by omega)
  change X.iCycles (𝟙 (M₁ p)) (middleArrow p) (N p q) = e.hom
  apply (cancel_epi e.inv).1
  rw [e.inv_hom_id, cyclesIsoH_inv, toCycles_i]
  have hα : twoδ₁Toδ₀ (𝟙 (M₁ p)) (middleArrow p) (middleArrow p) (by simp) =
      𝟙 (mk₁ (middleArrow p)) := by cat_disch
  rw [hα, Functor.map_id]

private theorem firstIso_eq (p q : ℤ) :
    firstIso X p q = pageIso X p q 0 ≪≫
      X.EIsoH (middleArrow p) (N p q - 1) (N p q) (N p q + 1) (by omega) (by omega) :=
  rfl

private theorem model_zero_proj (p q : ℤ) :
    (model X p q 0).proj = (model X p q 0).incl := by
  change X.πE (𝟙 (M₁ p)) (middleArrow p) (𝟙 (M₂ p))
      (N p q - 1) (N p q) (N p q + 1) (by omega) (by omega) ≫
      (pageIso X p q 0).inv =
    X.iCycles (𝟙 (M₁ p)) (middleArrow p) (N p q) ≫ (firstIso X p q).inv
  rw [← cyclesIsoH_hom_EIsoH_inv, ← initial_iCycles_hom, firstIso_eq,
    Iso.trans_inv, Category.assoc]

private instance model_zero_incl_isIso (p q : ℤ) : IsIso (model X p q 0).incl := by
  dsimp only [model]
  rw [initial_iCycles_hom]
  infer_instance

private def comparison (p q : ℤ) : ∀ k : ℕ,
    { e : (initialPageStage S (p, q) k).obj ≅ (model X p q k).obj //
      e.hom ≫ (model X p q k).incl = (initialPageStage S (p, q) k).incl ∧
      e.hom ≫ (model X p q k).proj = (initialPageStage S (p, q) k).proj }
  | 0 => by
    refine ⟨(asIso (model X p q 0).incl).symm, ?_, ?_⟩
    · exact Iso.inv_hom_id _
    · rw [model_zero_proj]
      exact Iso.inv_hom_id _
  | k + 1 => by
    let s := initialPageStage S (p, q) k
    let c := model X p q k
    let e := (comparison X p q k).1
    have heI : e.hom ≫ c.incl = s.incl := (comparison X p q k).2.1
    have heP : e.hom ≫ c.proj = s.proj := (comparison X p q k).2.2
    let ec := pageCyclesIso X p q k
    let ep := pageIso X p q k
    let πold := X.πE (cycleLeftArrow p k) (middleArrow p) (boundaryRightArrow p k)
      (N p q - 1) (N p q) (N p q + 1) (by omega) (by omega)
    let μ := leftMap X p q k
    have hf : s.proj ≫ ep.hom = e.hom ≫ πold := by
      apply (cancel_mono ep.inv).1
      simpa only [c, model, ep, πold, Category.assoc, Iso.hom_inv_id,
        Category.comp_id] using heP.symm
    have hg : (S.page (R k) (by dsimp [R]; omega)).iCycles (p, q) ≫ ep.hom =
        ec.hom ≫ μ := by
      apply (cancel_mono ep.inv).1
      simpa only [ep, ec, μ, Category.assoc, Iso.hom_inv_id, Category.comp_id] using
        (pageCyclesIso_i X p q k).symm
    let eb := asIso (pullback.map s.proj
      ((S.page (R k) (by dsimp [R]; omega)).iCycles (p, q)) πold μ
      e.hom ec.hom ep.hom hf hg)
    have hebF : eb.hom ≫ pullback.fst πold μ =
        pullback.fst s.proj ((S.page (R k) (by dsimp [R]; omega)).iCycles (p, q)) ≫
          e.hom := by dsimp only [eb]; cat_disch
    have hebS : eb.hom ≫ pullback.snd πold μ =
        pullback.snd s.proj ((S.page (R k) (by dsimp [R]; omega)).iCycles (p, q)) ≫
          ec.hom := by dsimp only [eb]; cat_disch
    let el : (model X p q (k + 1)).obj ≅ pullback πold μ :=
      X.initialCycleLeftPullbackIso (leftStep p k) (cycleLeftArrow p k)
        (middleArrow p) (boundaryRightArrow p k)
        (N p q - 1) (N p q) (N p q + 1) (by omega) (by omega)
    let κ := X.cyclesMap (cycleLeftArrow p (k + 1)) (middleArrow p)
      (cycleLeftArrow p k) (middleArrow p)
      (threeδ₁Toδ₀ (leftStep p k) (cycleLeftArrow p k) (middleArrow p)
        (cycleLeftArrow p (k + 1)) (Subsingleton.elim _ _)) (N p q)
    have hκ : κ ≫ X.iCycles (cycleLeftArrow p k) (middleArrow p) (N p q) =
        X.iCycles (cycleLeftArrow p (k + 1)) (middleArrow p) (N p q) := by
      simpa only [κ, Functor.map_id, Category.comp_id] using
        X.cyclesMap_i (cycleLeftArrow p (k + 1)) (middleArrow p)
          (cycleLeftArrow p k) (middleArrow p)
          (threeδ₁Toδ₀ (leftStep p k) (cycleLeftArrow p k) (middleArrow p)
            (cycleLeftArrow p (k + 1)) (Subsingleton.elim _ _))
          (𝟙 (mk₁ (middleArrow p))) (N p q)
    have helF : el.inv ≫ κ = pullback.fst πold μ := by
      apply (cancel_epi el.hom).1
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      exact (X.initialCycleLeftPullbackIso_fst (leftStep p k) (cycleLeftArrow p k)
        (middleArrow p) (boundaryRightArrow p k)
        (N p q - 1) (N p q) (N p q + 1) (by omega) (by omega)).symm
    let πnew := X.πE (cycleLeftArrow p (k + 1)) (middleArrow p) (boundaryRightArrow p k)
      (N p q - 1) (N p q) (N p q + 1) (by omega) (by omega)
    have helS : el.inv ≫ πnew = pullback.snd πold μ := by
      apply (cancel_epi el.hom).1
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      exact (X.initialCycleLeftPullbackIso_snd (leftStep p k) (cycleLeftArrow p k)
        (middleArrow p) (boundaryRightArrow p k)
        (N p q - 1) (N p q) (N p q + 1) (by omega) (by omega)).symm
    have helI : el.inv ≫ (model X p q (k + 1)).incl = pullback.fst πold μ ≫ c.incl := by
      have hi : el.inv ≫ X.iCycles (cycleLeftArrow p (k + 1)) (middleArrow p) (N p q) =
          pullback.fst πold μ ≫ X.iCycles (cycleLeftArrow p k) (middleArrow p) (N p q) := by
        rw [← hκ, ← Category.assoc, helF]
      simpa only [model, c, Category.assoc] using
        congrArg (fun t => t ≫ (firstIso X p q).inv) hi
    have hright : πnew ≫ rightMap X p q k =
        X.πE (cycleLeftArrow p (k + 1)) (middleArrow p) (boundaryRightArrow p (k + 1))
          (N p q - 1) (N p q) (N p q + 1) (by omega) (by omega) := by
      simpa only [πnew, rightMap, cyclesMap_id, Category.id_comp] using
        X.πE_map (cycleLeftArrow p (k + 1)) (middleArrow p) (boundaryRightArrow p k)
          (cycleLeftArrow p (k + 1)) (middleArrow p) (boundaryRightArrow p (k + 1))
          (fourδ₄Toδ₃ (cycleLeftArrow p (k + 1)) (middleArrow p) (boundaryRightArrow p k)
            (rightStep p k) (boundaryRightArrow p (k + 1)) (Subsingleton.elim _ _))
          (𝟙 (mk₂ (cycleLeftArrow p (k + 1)) (middleArrow p)))
          (N p q - 1) (N p q) (N p q + 1) (by cat_disch) (by omega) (by omega)
    have helP : el.inv ≫ (model X p q (k + 1)).proj =
        pullback.snd πold μ ≫ rightMap X p q k ≫ (pageIso X p q (k + 1)).inv := by
      dsimp only [model]
      rw [← hright, ← Category.assoc, helS]
    refine ⟨eb ≪≫ el.symm, ?_, ?_⟩
    · change (eb.hom ≫ el.inv) ≫ (model X p q (k + 1)).incl =
        pullback.fst s.proj ((S.page (R k) (by dsimp [R]; omega)).iCycles (p, q)) ≫ s.incl
      rw [Category.assoc, helI, ← Category.assoc, hebF, Category.assoc, heI]
    · change (eb.hom ≫ el.inv) ≫ (model X p q (k + 1)).proj =
        pullback.snd s.proj ((S.page (R k) (by dsimp [R]; omega)).iCycles (p, q)) ≫
          (S.page (R k) (by dsimp [R]; omega)).homologyπ (p, q) ≫
          (S.iso (R k) (R (k + 1)) (p, q) (by dsimp [R]; omega)
            (by dsimp [R]; omega)).hom
      rw [Category.assoc, helP, ← Category.assoc, hebS,
        Category.assoc, pageCyclesIso_projection]

/-- The original recursive stage is the finite-left-interval cycle object. -/
def initialPageFiniteCycleIso (p q : ℤ) (k : ℕ) :
    (initialPageStage S (p, q) k).obj ≅
      X.cycles (cycleLeftArrow p k) (middleArrow p) (p + q) := by
  exact (comparison X p q k).1

/-- The computed finite cycle object retains the original first-page inclusion. -/
@[reassoc]
theorem initialPageFiniteCycleIso_inclusion (p q : ℤ) (k : ℕ) :
    (initialPageFiniteCycleIso X p q k).hom ≫
        X.iCycles (cycleLeftArrow p k) (middleArrow p) (p + q) ≫
        (X.spectralSequenceFirstPageXIso coreE₁DecreasingCohomological (p, q)
          ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt) rfl rfl (p + q) rfl).inv =
      (initialPageStage S (p, q) k).incl := by
  exact (comparison X p q k).2.1

/-- The same comparison retains the original projection to the finite page. -/
@[reassoc]
theorem initialPageFiniteCycleIso_projection (p q : ℤ) (k : ℕ) :
    (initialPageFiniteCycleIso X p q k).hom ≫
        X.πE (cycleLeftArrow p k) (middleArrow p) (boundaryRightArrow p k)
          (p + q - 1) (p + q) (p + q + 1) (by omega) (by omega) ≫
        (X.spectralSequencePageXIso coreE₁DecreasingCohomological (1 + (k : ℤ))
          (by omega) (p, q) (cycleLeftIndex p k) ((-p - 1 : ℤ) : EInt)
          ((-p : ℤ) : EInt) (boundaryRightIndex p k)
          (by exact hL p q k) rfl rfl (by exact hR p q k)
          (p + q - 1) (p + q) (p + q + 1) rfl (by omega) (by omega)).inv =
      (initialPageStage S (p, q) k).proj := by
  exact (comparison X p q k).2.2

private theorem comparison_iCycles (p q : ℤ) (k : ℕ) :
    (initialPageFiniteCycleIso X p q k).hom ≫
        X.iCycles (cycleLeftArrow p k) (middleArrow p) (N p q) =
      (initialPageStage S (p, q) k).incl ≫ (firstIso X p q).hom := by
  apply (cancel_mono (firstIso X p q).inv).1
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact initialPageFiniteCycleIso_inclusion X p q k

/-- Transport of the recursive cycle subobject is the finite
connecting kernel, with its original inclusion into layer cohomology. -/
theorem initialPageCycleSubobject_transport (p q : ℤ) (k : ℕ) :
    (Subobject.map
      (X.spectralSequenceFirstPageXIso coreE₁DecreasingCohomological (p, q)
        ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt) rfl rfl (p + q) rfl).hom).obj
      (initialPageCycleSubobject S (p, q) k) =
        Subobject.mk (X.iCycles (cycleLeftArrow p k) (middleArrow p) (p + q)) := by
  letI := (initialPageStage S (p, q) k).mono_incl
  rw [initialPageCycleSubobject, Subobject.map_mk]
  exact Subobject.mk_eq_mk_of_comm _ _ (initialPageFiniteCycleIso X p q k)
    (comparison_iCycles X p q k)

private def boundaryKernelImageComparison (p q : ℤ) (k : ℕ) :
    { e : kernel (X.πE (cycleLeftArrow p k) (middleArrow p) (boundaryRightArrow p k)
        (N p q - 1) (N p q) (N p q + 1) (by omega) (by omega)) ≅
        image (X.δ (middleArrow p) (boundaryRightArrow p k)
          (N p q - 1) (N p q) (by omega)) //
      e.hom ≫ image.ι (X.δ (middleArrow p) (boundaryRightArrow p k)
          (N p q - 1) (N p q) (by omega)) =
        kernel.ι (X.πE (cycleLeftArrow p k) (middleArrow p) (boundaryRightArrow p k)
          (N p q - 1) (N p q) (N p q + 1) (by omega) (by omega)) ≫
          X.iCycles (cycleLeftArrow p k) (middleArrow p) (N p q) } := by
  let T := X.cokernelSequenceCyclesE (cycleLeftArrow p k) (middleArrow p)
    (boundaryRightArrow p k) (N p q - 1) (N p q) (N p q + 1) (by omega) (by omega)
  have hT := X.cokernelSequenceCyclesE_exact (cycleLeftArrow p k) (middleArrow p)
    (boundaryRightArrow p k) (N p q - 1) (N p q) (N p q + 1) (by omega) (by omega)
  letI : IsIso (imageToKernel' T.f T.g T.zero) := hT.isIso_imageToKernel'
  let e₁ := asIso (imageToKernel' T.f T.g T.zero)
  have he₁ : e₁.hom ≫ kernel.ι T.g = image.ι T.f := by
    simp only [e₁, imageToKernel', kernel.lift_ι]
  have he₁' : e₁.inv ≫ image.ι T.f = kernel.ι T.g := by
    apply (cancel_epi e₁.hom).1
    rw [← Category.assoc, e₁.hom_inv_id, Category.id_comp, he₁]
  let F : StrongEpiMonoFactorisation
      (X.δ (middleArrow p) (boundaryRightArrow p k) (N p q - 1) (N p q) (by omega)) :=
    { I := image T.f
      m := image.ι T.f ≫ X.iCycles (cycleLeftArrow p k) (middleArrow p) (N p q)
      e := factorThruImage T.f
      fac := by rw [← Category.assoc, image.fac]; exact X.δToCycles_iCycles _ _ _ _ _ _
      e_strong_epi := strongEpi_of_epi _ }
  let e₂ := IsImage.isoExt F.toMonoIsImage (Image.isImage
    (X.δ (middleArrow p) (boundaryRightArrow p k) (N p q - 1) (N p q) (by omega)))
  have he₂ : e₂.hom ≫ image.ι
      (X.δ (middleArrow p) (boundaryRightArrow p k) (N p q - 1) (N p q) (by omega)) =
      image.ι T.f ≫ X.iCycles (cycleLeftArrow p k) (middleArrow p) (N p q) :=
    IsImage.isoExt_hom_m _ _
  refine ⟨e₁.symm ≪≫ e₂, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, he₂, ← Category.assoc, he₁']

/-- Transport of the recursive boundary subobject is the image of the
original finite incoming spectral-object connecting morphism. -/
theorem initialPageBoundarySubobject_transport (p q : ℤ) (k : ℕ) :
    (Subobject.map
      (X.spectralSequenceFirstPageXIso coreE₁DecreasingCohomological (p, q)
        ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt) rfl rfl (p + q) rfl).hom).obj
      (initialPageBoundarySubobject S (p, q) k) =
        Subobject.mk (image.ι (X.δ (middleArrow p) (boundaryRightArrow p k)
          (p + q - 1) (p + q) (by omega))) := by
  let e := initialPageFiniteCycleIso X p q k
  let ep := pageIso X p q k
  let π := X.πE (cycleLeftArrow p k) (middleArrow p) (boundaryRightArrow p k)
    (N p q - 1) (N p q) (N p q + 1) (by omega) (by omega)
  have hp : (initialPageStage S (p, q) k).proj ≫ ep.hom = e.hom ≫ π := by
    apply (cancel_mono ep.inv).1
    simpa only [ep, π, Category.assoc, Iso.hom_inv_id, Category.comp_id] using
      (initialPageFiniteCycleIso_projection X p q k).symm
  let eK := kernel.mapIso (initialPageStage S (p, q) k).proj π e ep hp
  have heK : eK.hom ≫ kernel.ι π =
      kernel.ι (initialPageStage S (p, q) k).proj ≫ e.hom := kernel.lift_ι _ _ _
  let eB := (boundaryKernelImageComparison X p q k).1
  have heB := (boundaryKernelImageComparison X p q k).2
  letI := (initialPageStage S (p, q) k).mono_incl
  rw [initialPageBoundarySubobject, Subobject.map_mk]
  apply Subobject.mk_eq_mk_of_comm _ _ (eK ≪≫ eB)
  rw [Iso.trans_hom, Category.assoc, heB, ← Category.assoc, heK,
    Category.assoc, comparison_iCycles]

end InitialPageFiniteCycles

end CategoryTheory.Abelian.SpectralObject
