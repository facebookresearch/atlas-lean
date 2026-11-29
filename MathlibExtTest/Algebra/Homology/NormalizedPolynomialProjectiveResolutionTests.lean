/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialObject.NormalizedProjectiveResolution
public import MathlibExt.CategoryTheory.Comonad.BarResolution
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# A nonsplit polynomial-module bar resolution

The residue module F₂ over F₂[X] is killed by X and is not projective. Restriction to
F₂ preserves exactness and reflects isomorphisms. The canonical extension/restriction
bar has projective raw terms, and the adjunction unit supplies a native left extra
degeneracy only after restriction. The normalized factory therefore needs no
F₂[X]-linear contraction or projectivity of the residue module.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open CategoryTheory.Comonad
open scoped Simplicial TensorProduct

namespace NormalizedPolynomialProjectiveResolutionTests

private abbrev k := ZMod 2
private instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private abbrev R := Polynomial k
private abbrev evaluation : R →+* k := Polynomial.evalRingHom 0
private instance : Module R k := Module.compHom k evaluation
private abbrev C := ModuleCat.{0} R
private abbrev D := ModuleCat.{0} k
private abbrev M : C := ModuleCat.of R k
private abbrev Z : C := ModuleCat.of R R
private abbrev F : C ⥤ D := ModuleCat.restrictScalars (Polynomial.C : k →+* R)
private abbrev E : D ⥤ C := ModuleCat.extendScalars (Polynomial.C : k →+* R)
private abbrev adj : E ⊣ F := ModuleCat.extendRestrictScalarsAdj (Polynomial.C : k →+* R)
private abbrev G := adj.toComonad
private abbrev P := resolutionAugmented G M
private instance : OfNat (F.obj M) 1 := ⟨show F.obj M from (1 : M)⟩

private def residue : Z ⟶ M := ModuleCat.ofHom {
  toFun := evaluation
  map_add' := evaluation.map_add
  map_smul' := evaluation.map_mul }
private theorem residue_epi : Epi residue := (ModuleCat.epi_iff_surjective residue).2 (by
  intro x
  refine ⟨Polynomial.C x, ?_⟩
  exact Polynomial.eval_C)

private theorem x_torsion : (Polynomial.X : R) • (1 : M) = 0 := by
  change evaluation Polynomial.X * (1 : k) = 0
  simp [evaluation]

private theorem residue_nonsplit : ¬ ∃ s : M ⟶ Z, s ≫ residue = 𝟙 M := by
  rintro ⟨s, hs⟩
  have h := s.hom.map_smul (Polynomial.X : R) (1 : M)
  rw [x_torsion, map_zero] at h
  have hzero : (Polynomial.X : R) * s.hom (1 : M) = 0 := h.symm
  have hsone : s.hom (1 : M) = 0 :=
    (mul_eq_zero.1 hzero).resolve_left Polynomial.X_ne_zero
  have hv := ConcreteCategory.congr_hom hs (1 : M)
  change evaluation (s.hom (1 : M)) = (1 : k) at hv
  rw [hsone, map_zero] at hv
  exact zero_ne_one hv

private theorem target_not_projective : ¬ Projective M := by
  intro h
  letI : Projective M := h
  letI : Epi residue := residue_epi
  exact residue_nonsplit ⟨Projective.factorThru (𝟙 M) residue,
    Projective.factorThru_comp (𝟙 M) residue⟩

example : (1 : M) ≠ 0 := by decide
example : (Polynomial.X : R) • (1 : M) = 0 := x_torsion
example : ¬ ∃ s : M ⟶ Z, s ≫ residue = 𝟙 M := residue_nonsplit
example : ¬ Projective M := target_not_projective

private instance : F.PreservesEpimorphisms where
  preserves f := (ModuleCat.epi_iff_surjective (F.map f)).2
    ((ModuleCat.epi_iff_surjective f).1 inferInstance)

private theorem restriction_exact (S : ShortComplex C) (hS : S.Exact) : (S.map F).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
  exact hS
private instance : PreservesFiniteColimits F := by
  have h : PreservesFiniteLimits F ∧ PreservesFiniteColimits F :=
    ((CategoryTheory.Functor.exact_tfae F).out 2 4).mp restriction_exact
  exact h.2

-- Instantiate the short native proof from Cofree's frozen RawBarProjectivity support.
private theorem raw_projective (n : ℕ) : Projective (P.left.obj (op ⦋n⦌)) := by
  let V := F.obj ((comonadPow G n).obj M)
  have hV : Projective V := ModuleCat.projective_of_free (Module.Basis.ofVectorSpace k V)
  rw [resolutionAugmented_left, resolutionBar_obj, comonadPow_succ_obj_eq]
  exact adj.map_projective V hV

-- Recursive insertion at the actual outer end of the right-associated comonad powers.
private def extraS : (n : ℕ) → (Y : C) →
    (F.obj ((comonadPow G (n + 1)).obj Y) ⟶ F.obj ((comonadPow G (n + 2)).obj Y))
  | 0, Y => adj.unit.app (F.obj (G.obj Y))
  | n + 1, Y => extraS n (G.obj Y)

private theorem extraS_naturality (n : ℕ) {Y Z : C} (f : Y ⟶ Z) :
    extraS n Y ≫ F.map ((comonadPow G (n + 2)).map f) =
      F.map ((comonadPow G (n + 1)).map f) ≫ extraS n Z := by
  induction n generalizing Y Z with
  | zero => exact adj.unit_naturality (F.map (G.map f))
  | succ n ih => exact ih (G.map f)

private theorem epsilon_castSucc (n : ℕ) (Y : C) (i : Fin (n + 1)) :
    cobarEpsilonAtPos G (n + 1) i.castSucc Y = cobarEpsilonAtPos G n i (G.obj Y) := by
  simp only [cobarEpsilonAtPos, Fin.rev_castSucc]
  rfl
private theorem epsilon_last (n : ℕ) (Y : C) :
    cobarEpsilonAtPos G (n + 1) (Fin.last (n + 1)) Y =
      (comonadPow G (n + 1)).map (G.ε.app Y) := by
  simp only [cobarEpsilonAtPos, Fin.rev_last]
  rfl
private theorem delta_castSucc (n : ℕ) (Y : C) (i : Fin n) :
    cobarDeltaAtPos G (n + 1) i.castSucc Y = cobarDeltaAtPos G n i (G.obj Y) := by
  simp only [cobarDeltaAtPos, Fin.rev_castSucc]
  rfl
private theorem delta_last (n : ℕ) (Y : C) :
    cobarDeltaAtPos G (n + 1) (Fin.last n) Y = (comonadPow G n).map (G.δ.app Y) := by
  simp only [cobarDeltaAtPos, Fin.rev_last]
  rfl

private theorem extraS_first_face (n : ℕ) (Y : C) :
    extraS n Y ≫ F.map (cobarEpsilonAtPos G (n + 1) 0 Y) =
      𝟙 (F.obj ((comonadPow G (n + 1)).obj Y)) := by
  induction n generalizing Y with
  | zero =>
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, epsilon_castSucc]
    exact adj.right_triangle_components (G.obj Y)
  | succ n ih =>
    rw [show (0 : Fin (n + 3)) = (0 : Fin (n + 2)).castSucc from rfl,
      epsilon_castSucc]
    exact ih (G.obj Y)

private theorem extraS_last_face (n : ℕ) (Y : C) :
    extraS (n + 1) Y ≫ F.map (cobarEpsilonAtPos G (n + 2) (Fin.last (n + 2)) Y) =
      F.map (cobarEpsilonAtPos G (n + 1) (Fin.last (n + 1)) Y) ≫ extraS n Y := by
  rw [epsilon_last, epsilon_last]
  exact extraS_naturality n (G.ε.app Y)

private theorem extraS_face (n : ℕ) (Y : C) (i : Fin (n + 2)) :
    extraS (n + 1) Y ≫ F.map (cobarEpsilonAtPos G (n + 2) i.succ Y) =
      F.map (cobarEpsilonAtPos G (n + 1) i Y) ≫ extraS n Y := by
  induction n generalizing Y with
  | zero =>
    refine Fin.lastCases (extraS_last_face 0 Y) (fun j => ?_) i
    rw [show j.castSucc.succ = j.succ.castSucc from rfl, epsilon_castSucc, epsilon_castSucc]
    have hj : j = 0 := Fin.eq_zero j
    subst j
    exact adj.unit_naturality (F.map (G.ε.app (G.obj Y)))
  | succ n ih =>
    refine Fin.lastCases (extraS_last_face (n + 1) Y) (fun j => ?_) i
    rw [show j.castSucc.succ = j.succ.castSucc from rfl, epsilon_castSucc, epsilon_castSucc]
    exact ih (G.obj Y) j

private theorem extraS_last_degeneracy (n : ℕ) (Y : C) :
    extraS n Y ≫ F.map (cobarDeltaAtPos G (n + 2) (Fin.last (n + 1)) Y) =
      F.map (cobarDeltaAtPos G (n + 1) (Fin.last n) Y) ≫ extraS (n + 1) Y := by
  rw [delta_last, delta_last]
  cases n with
  | zero => exact adj.unit_naturality (F.map (G.δ.app Y))
  | succ n => exact extraS_naturality n (G.δ.app Y)

private theorem extraS_degeneracy (n : ℕ) (Y : C) (i : Fin (n + 1)) :
    extraS n Y ≫ F.map (cobarDeltaAtPos G (n + 2) i.succ Y) =
      F.map (cobarDeltaAtPos G (n + 1) i Y) ≫ extraS (n + 1) Y := by
  induction n generalizing Y with
  | zero =>
    refine Fin.lastCases (extraS_last_degeneracy 0 Y) (fun j => Fin.elim0 j) i
  | succ n ih =>
    refine Fin.lastCases (extraS_last_degeneracy (n + 1) Y) (fun j => ?_) i
    rw [show j.castSucc.succ = j.succ.castSucc from rfl, delta_castSucc, delta_castSucc]
    exact ih (G.obj Y) j

private abbrev mappedP := NormalizedAugmentation.mapped F P
private def moduleExtra : SimplicialObject.Augmented.ExtraDegeneracy mappedP where
  s' := adj.unit.app (F.obj M)
  s n := extraS n M
  s'_comp_ε := by
    change adj.unit.app (F.obj M) ≫ F.map (G.ε.app M) = 𝟙 _
    exact adj.right_triangle_components M
  s₀_comp_δ₁ := by
    let B := resolutionBar G M
    have hFace := congrArg (fun d : B.obj (op ⦋1⦌) ⟶ B.obj (op ⦋0⦌) => F.map d)
      (resolutionBar_face_one_degree_one G M)
    have hComp := congrArg (fun d : F.obj (B.obj (op ⦋1⦌)) ⟶ F.obj (B.obj (op ⦋0⦌)) =>
      (extraS 0 M : F.obj (B.obj (op ⦋0⦌)) ⟶ F.obj (B.obj (op ⦋1⦌))) ≫ d) hFace
    have hAug : mappedP.hom.app (op ⦋0⦌) = F.map (G.ε.app M) := by
      change F.map (P.hom.app (op ⦋0⦌)) ≫ 𝟙 _ = _
      exact (Category.comp_id _).trans
        (congrArg (fun a : B.obj (op ⦋0⦌) ⟶ M => F.map a) (resolutionAugmented_hom_zero G M))
    have hAugComp := congrArg (fun a : F.obj (B.obj (op ⦋0⦌)) ⟶ F.obj M =>
      a ≫ adj.unit.app (F.obj M)) hAug
    exact hComp.trans ((adj.unit_naturality (F.map (G.ε.app M))).trans hAugComp.symm)
  s_comp_δ₀ n := by
    let B := resolutionBar G M
    have hFace := congrArg (fun d : B.obj (op ⦋n + 1⦌) ⟶ B.obj (op ⦋n⦌) => F.map d)
      (resolutionBar_map_δ_op G M (0 : Fin (n + 2)))
    have hComp := congrArg (fun d : F.obj (B.obj (op ⦋n + 1⦌)) ⟶ F.obj (B.obj (op ⦋n⦌)) =>
      (extraS n M : F.obj (B.obj (op ⦋n⦌)) ⟶ F.obj (B.obj (op ⦋n + 1⦌))) ≫ d) hFace
    exact hComp.trans (extraS_first_face n M)
  s_comp_δ n i := by
    let B := resolutionBar G M
    have hNext := congrArg (fun d : B.obj (op ⦋n + 2⦌) ⟶ B.obj (op ⦋n + 1⦌) => F.map d)
      (resolutionBar_map_δ_op G M i.succ)
    have hPrev := congrArg (fun d : B.obj (op ⦋n + 1⦌) ⟶ B.obj (op ⦋n⦌) => F.map d)
      (resolutionBar_map_δ_op G M i)
    have hLeft := congrArg
      (fun d : F.obj (B.obj (op ⦋n + 2⦌)) ⟶ F.obj (B.obj (op ⦋n + 1⦌)) =>
        (extraS (n + 1) M : F.obj (B.obj (op ⦋n + 1⦌)) ⟶ F.obj (B.obj (op ⦋n + 2⦌))) ≫ d)
      hNext
    have hRight := congrArg
      (fun d : F.obj (B.obj (op ⦋n + 1⦌)) ⟶ F.obj (B.obj (op ⦋n⦌)) =>
        d ≫ (extraS n M : F.obj (B.obj (op ⦋n⦌)) ⟶ F.obj (B.obj (op ⦋n + 1⦌)))) hPrev
    exact hLeft.trans ((extraS_face n M i).trans hRight.symm)
  s_comp_σ n i := by
    let B := resolutionBar G M
    have hNext := congrArg (fun d : B.obj (op ⦋n + 1⦌) ⟶ B.obj (op ⦋n + 2⦌) => F.map d)
      (resolutionBar_map_σ_op G M i.succ)
    have hPrev := congrArg (fun d : B.obj (op ⦋n⦌) ⟶ B.obj (op ⦋n + 1⦌) => F.map d)
      (resolutionBar_map_σ_op G M i)
    have hLeft := congrArg
      (fun d : F.obj (B.obj (op ⦋n + 1⦌)) ⟶ F.obj (B.obj (op ⦋n + 2⦌)) =>
        (extraS n M : F.obj (B.obj (op ⦋n⦌)) ⟶ F.obj (B.obj (op ⦋n + 1⦌))) ≫ d) hNext
    have hRight := congrArg
      (fun d : F.obj (B.obj (op ⦋n⦌)) ⟶ F.obj (B.obj (op ⦋n + 1⦌)) =>
        d ≫ (extraS (n + 1) M : F.obj (B.obj (op ⦋n + 1⦌)) ⟶ F.obj (B.obj (op ⦋n + 2⦌))))
      hPrev
    exact hLeft.trans ((extraS_degeneracy n M i).trans hRight.symm)

private abbrev ε₀ := P.hom.app (op ⦋0⦌)
private def rawUnit : P.left.obj (op ⦋0⦌) := (adj.unit.app (F.obj M)).hom (1 : F.obj M)
private def rawX : P.left.obj (op ⦋0⦌) := (Polynomial.X : R) • rawUnit
private theorem rawUnit_augmentation : ε₀.hom rawUnit = (1 : M) := by
  have h := ConcreteCategory.congr_hom (adj.right_triangle_components M) (1 : F.obj M)
  change ε₀.hom rawUnit = (1 : M) at h
  exact h
private theorem rawX_augmentation : ε₀.hom rawX = 0 := by
  rw [rawX, ε₀.hom.map_smul, rawUnit_augmentation]
  exact x_torsion

-- A separate adjunction map detects the raw unit in the regular polynomial module.
private def coefficientToRing : F.obj M ⟶ F.obj Z :=
  ModuleCat.ofHom (X := F.obj M) (Y := F.obj Z)
    { toFun := fun a => Polynomial.C (show k from a)
      map_add' := fun a b => Polynomial.C.map_add (show k from a) (show k from b)
      map_smul' := fun c a => by
        change Polynomial.C (ConcreteCategory.hom ((F.obj M).smul c) a) =
          ConcreteCategory.hom ((F.obj Z).smul c) (Polynomial.C (show k from a))
        rw [ModuleCat.smul_restrictScalars, ModuleCat.smul_restrictScalars]
        change Polynomial.C (evaluation (Polynomial.C c) * (show k from a)) =
          Polynomial.C c * Polynomial.C (show k from a)
        have hc : evaluation (Polynomial.C c) = c := Polynomial.eval_C
        rw [hc, Polynomial.C.map_mul] }
private def rawDecoder : P.left.obj (op ⦋0⦌) ⟶ Z :=
  (adj.homEquiv (F.obj M) Z).symm coefficientToRing
private theorem rawDecoder_unit : rawDecoder.hom rawUnit = (1 : R) := by
  have h := (adj.homEquiv (F.obj M) Z).apply_symm_apply coefficientToRing
  change adj.unit.app (F.obj M) ≫ F.map rawDecoder = coefficientToRing at h
  have hv := congrArg (fun f : F.obj M ⟶ F.obj Z => f.hom (1 : F.obj M)) h
  have hc : (adj.unit.app (F.obj M) ≫ F.map rawDecoder).hom (1 : F.obj M) =
      (F.map rawDecoder).hom ((adj.unit.app (F.obj M)).hom (1 : F.obj M)) :=
    ModuleCat.comp_apply _ _ _
  have hr : (F.map rawDecoder).hom ((adj.unit.app (F.obj M)).hom (1 : F.obj M)) =
      rawDecoder.hom rawUnit := rfl
  have hd : coefficientToRing.hom (1 : F.obj M) = Polynomial.C (1 : k) := rfl
  exact hr.symm.trans (hc.symm.trans (hv.trans (hd.trans Polynomial.C.map_one)))
private theorem rawDecoder_x : rawDecoder.hom rawX = (Polynomial.X : R) := by
  rw [rawX, rawDecoder.hom.map_smul, rawDecoder_unit]
  change (Polynomial.X : R) * 1 = Polynomial.X
  exact mul_one _
private theorem rawX_ne_zero : rawX ≠ 0 := by
  intro h
  have h' := congrArg rawDecoder.hom h
  rw [rawDecoder_x, map_zero] at h'
  exact Polynomial.X_ne_zero h'

private theorem barAugmentation_nonsplit :
    ¬ ∃ s : M ⟶ P.left.obj (op ⦋0⦌), s ≫ ε₀ = 𝟙 M := by
  rintro ⟨s, hs⟩
  let _ : Projective (P.left.obj (op ⦋0⦌)) := raw_projective 0
  let h : Retract M (P.left.obj (op ⦋0⦌)) := { i := s, r := ε₀, retract := hs }
  exact target_not_projective h.projective

private def positiveX : P.left.obj (op ⦋1⦌) := (extraS 0 M).hom rawX
private theorem positiveX_faces :
    (P.left.δ (0 : Fin 2)).hom positiveX = rawX ∧
      (P.left.δ (1 : Fin 2)).hom positiveX = 0 := by
  have h₀ := ConcreteCategory.congr_hom (moduleExtra.s_comp_δ₀ 0) rawX
  have h₁ := ConcreteCategory.congr_hom moduleExtra.s₀_comp_δ₁ rawX
  change (P.left.δ (0 : Fin 2)).hom positiveX = rawX at h₀
  change (P.left.δ (1 : Fin 2)).hom positiveX =
    (adj.unit.app (F.obj M)).hom (ε₀.hom rawX) at h₁
  have hε : (show F.obj M from ε₀.hom rawX) = 0 := rawX_augmentation
  have hz : (adj.unit.app (F.obj M)).hom (0 : F.obj M) = 0 :=
    map_zero (adj.unit.app (F.obj M)).hom
  exact ⟨h₀, h₁.trans ((congrArg (adj.unit.app (F.obj M)).hom hε).trans hz)⟩
private abbrev barComplex := (alternatingFaceMapComplex C).obj P.left
private theorem positiveX_boundary : (barComplex.d 1 0).hom positiveX = rawX := by
  have h : barComplex.d 1 0 = P.left.δ (0 : Fin 2) - P.left.δ (1 : Fin 2) := by
    rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
      sub_eq_add_neg]
  have hv := ConcreteCategory.congr_hom h positiveX
  change (barComplex.d 1 0).hom positiveX =
    (P.left.δ (0 : Fin 2)).hom positiveX - (P.left.δ (1 : Fin 2)).hom positiveX at hv
  rw [positiveX_faces.1, positiveX_faces.2, sub_zero] at hv
  exact hv

private abbrev resolution :=
  SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
    F P raw_projective moduleExtra
private instance : OfNat (((ChainComplex.single₀ C).obj P.right).X 0) 1 :=
  ⟨show ((ChainComplex.single₀ C).obj P.right).X 0 from (1 : M)⟩
private abbrev projection := DoldKan.PInftyToNormalizedMooreComplex P.left
private abbrev inclusion := inclusionOfMooreComplexMap P.left
private def normalizedUnit : resolution.complex.X 0 := (projection.f 0).hom rawUnit
private def normalizedX : resolution.complex.X 0 := (projection.f 0).hom rawX
private theorem projection_inclusion (z : P.left.obj (op ⦋0⦌)) :
    (inclusion.f 0).hom ((projection.f 0).hom z) = z := by
  have h := congrArg (fun f : barComplex ⟶ barComplex => f.f 0)
    (DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap P.left)
  have h' : projection.f 0 ≫ inclusion.f 0 = 𝟙 (barComplex.X 0) := by
    exact (HomologicalComplex.comp_f projection inclusion 0).symm.trans
      (h.trans DoldKan.PInfty_f_0)
  exact ConcreteCategory.congr_hom h' z
private theorem normalized_augmentation (z : P.left.obj (op ⦋0⦌)) :
    (resolution.π.f 0).hom ((projection.f 0).hom z) = ε₀.hom z := by
  rw [SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy_π,
    NormalizedAugmentation.augmentation, HomologicalComplex.comp_f]
  change ε₀.hom ((inclusion.f 0).hom ((projection.f 0).hom z)) = ε₀.hom z
  rw [projection_inclusion]

example (n : ℕ) : Projective (P.left.obj (op ⦋n⦌)) := raw_projective n
example : ¬ ∃ s : M ⟶ P.left.obj (op ⦋0⦌), s ≫ ε₀ = 𝟙 M := barAugmentation_nonsplit
example : rawDecoder.hom rawUnit = 1 := rawDecoder_unit
example : rawX ≠ 0 := rawX_ne_zero
example : (barComplex.d 1 0).hom positiveX = rawX := positiveX_boundary
example : (barComplex.d 1 0).hom positiveX ≠ 0 := by
  rw [positiveX_boundary]
  exact rawX_ne_zero
example : resolution.complex = (normalizedMooreComplex C).obj P.left :=
  SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy_complex
    F P raw_projective moduleExtra
example : resolution.π = NormalizedAugmentation.augmentation P :=
  SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy_π
    F P raw_projective moduleExtra
example : (resolution.π.f 0).hom normalizedUnit = 1 :=
  (normalized_augmentation rawUnit).trans rawUnit_augmentation
example : (resolution.π.f 0).hom normalizedUnit ≠ 0 := by
  have hv : (resolution.π.f 0).hom normalizedUnit = 1 :=
    (normalized_augmentation rawUnit).trans rawUnit_augmentation
  intro h
  have hzero := h.symm.trans hv
  change (0 : k) = 1 at hzero
  exact zero_ne_one hzero
example : (resolution.π.f 0).hom normalizedX = 0 :=
  (normalized_augmentation rawX).trans rawX_augmentation

end NormalizedPolynomialProjectiveResolutionTests

end
