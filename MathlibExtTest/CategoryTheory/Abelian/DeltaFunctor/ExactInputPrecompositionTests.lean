/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Abelian.DeltaFunctor.Precomposition
import MathlibExt.CategoryTheory.Abelian.DeltaFunctor.FromNonnegativeCochains
import MathlibExt.CategoryTheory.Abelian.DeltaFunctor.DimensionShift
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.NormNum

/-!
# Exact input transport and a nonzero torsion boundary

The source disk short exact sequence has a genuinely nonzero connecting
isomorphism. Exact precomposition by the identity retains that boundary.
The coefficient object is a lifted residue module, so the assertion keeps
its nonzero order-three element at an independent carrier height.
-/

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

noncomputable section

namespace ExactInputPrecompositionTests

private abbrev C := ModuleCat.{2} ℤ
private abbrev X : C := ModuleCat.of ℤ (ULift.{2} (ZMod 3))
private abbrev A := ChainComplex C ℕ

private theorem identityExact (K : ShortComplex A) (hK : K.ShortExact) :
    (K.map (𝟭 A)).ShortExact := by
  change K.ShortExact
  exact hK

private theorem identityExactFamily (K : ShortComplex.ShortExactSequences A) :
    (K.obj.map (𝟭 A)).ShortExact := identityExact K.obj K.property

private abbrev T :=
  HomologicalDeltaFunctor.ofNonnegativeChains A C (𝟭 A) identityExactFamily

/-- `X` placed in degree zero. -/
private def pt₀ : ℕ → C
  | 0 => X
  | _ + 1 => 0

/-- `X` placed in degrees one and zero. -/
private def disk : ℕ → C
  | 0 => X
  | 1 => X
  | _ + 2 => 0

/-- `X` placed in degree one. -/
private def pt₁ : ℕ → C
  | 0 => 0
  | 1 => X
  | _ + 2 => 0

/-- The differential of the disk: the identity of `X` from degree one to degree zero. -/
private def diskD : (n : ℕ) → disk (n + 1) ⟶ disk n
  | 0 => 𝟙 X
  | _ + 1 => 0

/-- The degreewise inclusion of `X` in degree zero. -/
private def diskιf : (n : ℕ) → pt₀ n ⟶ disk n
  | 0 => 𝟙 X
  | _ + 1 => 0

/-- The degreewise projection onto `X` in degree one. -/
private def diskπf : (n : ℕ) → disk n ⟶ pt₁ n
  | 0 => 0
  | 1 => 𝟙 X
  | _ + 2 => 0

/-- The complex `X` concentrated in degree zero. -/
private def pt₀Complex : ChainComplex C ℕ :=
  ChainComplex.of (pt₀) (fun _ => 0) (fun _ => zero_comp)

/-- The acyclic complex `X = X` in degrees one and zero. -/
private def diskComplex : ChainComplex C ℕ :=
  ChainComplex.of (disk) (diskD) (fun _ => zero_comp)

/-- The complex `X` concentrated in degree one. -/
private def pt₁Complex : ChainComplex C ℕ :=
  ChainComplex.of (pt₁) (fun _ => 0) (fun _ => zero_comp)

/-- The inclusion of the degree-zero copy of `X`. -/
private def diskι : pt₀Complex ⟶ diskComplex :=
  ChainComplex.ofHom (diskιf) (fun _ => (isZero_zero C).eq_of_src _ _)

/-- The projection onto the degree-one copy of `X`. -/
private def diskπ : diskComplex ⟶ pt₁Complex :=
  ChainComplex.ofHom (diskπf) (fun n => match n with
    | 0 => (isZero_zero C).eq_of_tgt _ _
    | _ + 1 => (isZero_zero C).eq_of_src _ _)

/-- The short complex `X[0] → (X = X) → X[1]`. -/
private def diskSequence : ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk (diskι) (diskπ) (by
    apply HomologicalComplex.Hom.ext
    funext n
    change diskι.f n ≫ diskπ.f n = (0 : pt₀Complex.X n ⟶ pt₁Complex.X n)
    match n with
    | 0 => exact (isZero_zero C).eq_of_tgt _ _
    | _ + 1 => exact (isZero_zero C).eq_of_src _ _)

private lemma diskSequence_shortExact : diskSequence.ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  match n with
  | 0 =>
    refine ShortComplex.ShortExact.mk' ?_ (inferInstanceAs (Mono (𝟙 X)))
      ((isZero_zero C).epi _)
    exact (ShortComplex.exact_iff_epi _ ((isZero_zero C).eq_of_tgt _ _)).2
      (inferInstanceAs (Epi (𝟙 X)))
  | 1 =>
    refine ShortComplex.ShortExact.mk' ?_ ((isZero_zero C).mono _)
      (inferInstanceAs (Epi (𝟙 X)))
    exact (ShortComplex.exact_iff_mono _ ((isZero_zero C).eq_of_src _ _)).2
      (inferInstanceAs (Mono (𝟙 X)))
  | _ + 2 =>
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ (isZero_zero C))
      ((isZero_zero C).mono _) ((isZero_zero C).epi _)

/-- The disk sequence as an object of the category of short exact sequences. -/
private def diskSES : ShortComplex.ShortExactSequences (ChainComplex C ℕ) :=
  ⟨diskSequence, diskSequence_shortExact⟩

private lemma diskComplex_d_one_zero : (diskComplex).d 1 0 = diskD 0 :=
  ChainComplex.of_d (disk) (diskD) 0

private lemma diskComplex_exactAt_zero : (diskComplex).ExactAt 0 := by
  rw [HomologicalComplex.exactAt_iff' _ 1 0 0 (by simp) (by simp)]
  refine (ShortComplex.exact_iff_epi _ ((diskComplex).shape 0 0 (by simp))).2 ?_
  change Epi ((diskComplex).d 1 0)
  rw [diskComplex_d_one_zero]
  exact inferInstanceAs (Epi (𝟙 X))

private lemma diskComplex_exactAt_one : (diskComplex).ExactAt 1 := by
  rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp)]
  refine (ShortComplex.exact_iff_mono _ (ChainComplex.of_d (disk) (diskD) 1)).2 ?_
  change Mono ((diskComplex).d 1 0)
  rw [diskComplex_d_one_zero]
  exact inferInstanceAs (Mono (𝟙 X))

/-- Degree-zero homology of `X[0]` is `X`. -/
private def pt₀HomologyIso : (pt₀Complex).homology 0 ≅ X :=
  ((pt₀Complex).isoHomologyπ 1 0 (by simp) (ChainComplex.of_d (pt₀) (fun _ => 0) 0)).symm ≪≫
    (pt₀Complex).iCyclesIso 0 0 (by simp) ((pt₀Complex).shape 0 0 (by simp))

/-- The boundary `H₁(X[1]) → H₀(X[0])` is a dimension-shift isomorphism. -/
private lemma isIso_disk_connecting :
    IsIso ((T.connecting 0).app (diskSES)) :=
  T.isIso_connecting_of_isZero_middle 0 (diskSES)
    diskComplex_exactAt_zero.isZero_homology (diskComplex_exactAt_one).isZero_homology

/-- The connecting map of the disk sequence is nonzero whenever `X` is nonzero. -/
private lemma disk_connecting_ne_zero (hX : ¬ IsZero X) :
    (T.connecting 0).app (diskSES) ≠ 0 := by
  intro h
  have := isIso_disk_connecting
  apply hX
  refine IsZero.of_iso ?_ pt₀HomologyIso.symm
  rw [IsZero.iff_id_eq_zero]
  let δ := (T.connecting 0).app (diskSES)
  calc 𝟙 _ = inv δ ≫ δ := (IsIso.inv_hom_id δ).symm
    _ = inv δ ≫ 0 := congrArg (inv δ ≫ ·) h
    _ = 0 := comp_zero

/-- The disk sequence does not split when `X` is nonzero: a retraction of the
inclusion would factor the identity of `H₀(X[0]) ≅ X` through `H₀(X = X) = 0`. -/
private lemma diskSequence_not_split (hX : ¬ IsZero X) : IsEmpty diskSequence.Splitting := by
  refine ⟨fun s => hX ?_⟩
  refine IsZero.of_iso ?_ pt₀HomologyIso.symm
  change IsZero (diskSequence.X₁.homology 0)
  rw [IsZero.iff_id_eq_zero]
  have h := congrArg (fun φ => HomologicalComplex.homologyMap φ 0) s.f_r
  simp only [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at h
  rw [← h, show HomologicalComplex.homologyMap diskSequence.f 0 = 0 from
    diskComplex_exactAt_zero.isZero_homology.eq_of_tgt _ _, zero_comp]


private abbrev S := diskSES

private abbrev transported :=
  HomologicalDeltaFunctor.precompose (𝟭 A) identityExact T

private lemma coefficient_not_zero : ¬ IsZero X := by
  intro h
  have hid := h.eq_of_src (𝟙 X) 0
  have hx := congrArg
    (fun f : X ⟶ X => (f.hom (ULift.up (1 : ZMod 3))).down) hid
  change (1 : ZMod 3) = 0 at hx
  exact (by decide : (1 : ZMod 3) ≠ 0) hx

/-- The raw lifted coefficient is nonzero and has order three before any
connecting comparison is chosen. -/
example : (ULift.up (1 : ZMod 3) : X) ≠ 0 ∧
    (3 : ℕ) • (ULift.up (1 : ZMod 3) : X) = 0 := by
  constructor
  · intro h
    have hx := congrArg ULift.down h
    exact (by decide : (1 : ZMod 3) ≠ 0) hx
  · apply ULift.ext
    change (3 : ℕ) • (1 : ZMod 3) = 0
    rw [nsmul_eq_mul, ZMod.natCast_self 3, zero_mul]

/-- Canonical exact input evaluation retains the actual non-split disk boundary. -/
example : (transported.connecting 0).app S = (T.connecting 0).app S := rfl

/-- The boundary remains an isomorphism; this conclusion is earned from the
acyclic middle disk, without an isomorphism premise. -/
example : IsIso ((transported.connecting 0).app S) := by
  change IsIso ((T.connecting 0).app S)
  exact isIso_disk_connecting

/-- The transported boundary is genuinely nonzero at the lifted torsion object. -/
example : (transported.connecting 0).app S ≠ 0 := by
  change (T.connecting 0).app S ≠ 0
  exact disk_connecting_ne_zero coefficient_not_zero

/-- The source exact sequence has no splitting, as detected by the nonzero boundary. -/
example : IsEmpty diskSequence.Splitting :=
  diskSequence_not_split coefficient_not_zero

/-- Naturality uses the genuine threefold endomorphism of the exact input,
including both endpoint maps. -/
example :
    (T.T 1).map (𝟙 S.obj.X₃ + 𝟙 S.obj.X₃ + 𝟙 S.obj.X₃) ≫
        (T.connecting 0).app S =
      (T.connecting 0).app S ≫
        (T.T 0).map (𝟙 S.obj.X₁ + 𝟙 S.obj.X₁ + 𝟙 S.obj.X₁) := by
  let e : S.obj ⟶ S.obj :=
    { τ₁ := 𝟙 S.obj.X₁ + 𝟙 S.obj.X₁ + 𝟙 S.obj.X₁
      τ₂ := 𝟙 S.obj.X₂ + 𝟙 S.obj.X₂ + 𝟙 S.obj.X₂
      τ₃ := 𝟙 S.obj.X₃ + 𝟙 S.obj.X₃ + 𝟙 S.obj.X₃
      comm₁₂ := by simp only [Preadditive.add_comp, Preadditive.comp_add,
        Category.id_comp, Category.comp_id]
      comm₂₃ := by simp only [Preadditive.add_comp, Preadditive.comp_add,
        Category.id_comp, Category.comp_id] }
  let f : S ⟶ S := (ShortComplex.isShortExact A).homMk e
  have h := HomologicalDeltaFunctor.precompose_connecting_naturality
    (𝟭 A) identityExact T 0 f
  change (T.T 1).map f.hom.τ₃ ≫ (T.connecting 0).app S =
    (T.connecting 0).app S ≫ (T.T 0).map f.hom.τ₁ at h
  dsimp only [f, e, ObjectProperty.homMk] at h
  exact h


private abbrev C' := ModuleCat.{4} ℤ
private abbrev lift : C ⥤ C' := ModuleCat.uliftFunctor.{4, 2} ℤ
private abbrev A' := ChainComplex C' ℕ
private abbrev R : A ⥤ A' := lift.mapHomologicalComplex (ComplexShape.down ℕ)

private theorem liftExact (K : ShortComplex A) (hK : K.ShortExact) :
    (K.map R).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  have hn := (HomologicalComplex.shortExact_iff_degreewise_shortExact K).mp hK n
  have h := hn.map_of_exact lift
  change ((K.map R).map (HomologicalComplex.eval C' (ComplexShape.down ℕ) n)).ShortExact
  exact h

private theorem identityExactFamily' (K : ShortComplex.ShortExactSequences A') :
    (K.obj.map (𝟭 A')).ShortExact := by
  change K.obj.ShortExact
  exact K.property

private abbrev T' :=
  HomologicalDeltaFunctor.ofNonnegativeChains A' C' (𝟭 A') identityExactFamily'

/-- Exact precomposition from carrier height two to height four evaluates
its connecting map on the genuinely lifted disk exact input. -/
example :
    ((HomologicalDeltaFunctor.precompose R liftExact T').connecting 0).app S =
      (T'.connecting 0).app ((ShortComplex.mapFunctor R liftExact).obj S) :=
  HomologicalDeltaFunctor.precompose_connecting_app R liftExact T' 0 S

/-- The actual lifted disk differential still sends the raw residue unit
to itself at the larger target coefficient height. -/
example :
    ((R.obj diskComplex).d 1 0).hom
      (ULift.up (ULift.up (1 : ZMod 3))) =
        ULift.up (ULift.up (1 : ZMod 3)) := by
  change (lift.map (diskComplex.d 1 0)).hom _ = _
  rw [diskComplex_d_one_zero]
  rfl

end ExactInputPrecompositionTests
