/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/CategoryTheory/Abelian/Projective/Resolution.lean` (Mathlib):
Copyright (c) 2022 Jujian Zhang. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Markus Himmel, Kim Morrison, Jakob von Raumer, Joël Riou
-/


module

import MathlibExt.CategoryTheory.Abelian.Projective.AugmentedExactComparison
import MathlibExt.CategoryTheory.Abelian.Projective.ComplexLift
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Degree-one lifts and nonidentity projective comparison homotopies

The resolution starts with the actual quotient ℤ → ℤ/2 and continues through the
native projective syzygies. Its degree-zero object is ℤ. A free-term source has
differential ×2 in degree one and zero higher differentials. The augmentation
forces the degree-zero lift of 1 to be odd, and the chain equation then detects
a nonzero degree-one lift boundary.

The identity and multiplication by three on this resolution have the same
augmentation but are different maps. Their comparison homotopy has degree-zero
boundary −2 on 1, so its degree-one component cannot vanish.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace ProjectiveBoundaryLiftTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev N : C := ModuleCat.of ℤ (ZMod 2)
private abbrev quotient : Z ⟶ N :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (ZMod 2) 1)

private lemma quotient_apply (z : ℤ) : quotient.hom z = (z : ZMod 2) := by
  simp only [quotient, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply]
  simp

private instance : Epi quotient := by
  apply (ModuleCat.epi_iff_surjective quotient).mpr
  intro a
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (n := 2) a
  exact ⟨z, (quotient_apply z).trans hz⟩

-- The successor retains the native projective syzygy and its actual kernel differential.
private abbrev QNext {X₀ X₁ : C} (f : X₁ ⟶ X₀) :
    Σ' (X₂ : C) (d : X₂ ⟶ X₁), d ≫ f = 0 :=
  ⟨Projective.syzygies f, Projective.d f,
    (Category.assoc (Projective.π (kernel f)) (kernel.ι f) f).trans
      ((congrArg (fun g : kernel f ⟶ X₀ => Projective.π (kernel f) ≫ g)
        (kernel.condition f)).trans comp_zero)⟩

-- The native chain constructor is instantiated at this epimorphism, before any comparison.
private abbrev QComplex : ChainComplex C ℕ :=
  ChainComplex.mk' Z (Projective.syzygies quotient) (Projective.d quotient) QNext

private lemma Q_d_one_zero : QComplex.d 1 0 = Projective.d quotient :=
  ChainComplex.mk'_d_1_0 Z (Projective.syzygies quotient) (Projective.d quotient) QNext

private instance Q_projective (n : ℕ) : Projective (QComplex.X n) := by
  obtain (_ | _ | n) := n
  · change Projective Z
    infer_instance
  · change Projective (Projective.syzygies quotient)
    infer_instance
  · let e : QComplex.X (n + 2) ≅ Projective.syzygies (QComplex.d (n + 1) n) :=
      ChainComplex.mk'XIso Z (Projective.syzygies quotient) (Projective.d quotient) QNext n
    exact Projective.of_iso e.symm
      (inferInstanceAs (Projective (Projective.syzygies (QComplex.d (n + 1) n))))

private lemma Q_exact_succ (n : ℕ) : QComplex.ExactAt (n + 1) := by
  let f : QComplex.X (n + 1) ⟶ QComplex.X n := QComplex.d (n + 1) n
  let S : ShortComplex C := ShortComplex.mk (Projective.d f) f (QNext f).2.2
  let T : ShortComplex C := ShortComplex.mk (QComplex.d (n + 2) (n + 1)) f
    (QComplex.d_comp_d (n + 2) (n + 1) n)
  let e₁ : QComplex.X (n + 2) ≅ Projective.syzygies f :=
    ChainComplex.mk'XIso Z (Projective.syzygies quotient) (Projective.d quotient) QNext n
  have hd : QComplex.d (n + 2) (n + 1) = e₁.hom ≫ Projective.d f :=
    ChainComplex.mk'_d Z (Projective.syzygies quotient) (Projective.d quotient) QNext n
  let e : T ≅ S := ShortComplex.isoMk e₁
    (Iso.refl (QComplex.X (n + 1))) (Iso.refl (QComplex.X n))
    (by
      change e₁.hom ≫ Projective.d f = QComplex.d (n + 2) (n + 1) ≫ 𝟙 _
      exact hd.symm.trans (Category.comp_id _).symm)
    (by
      change 𝟙 _ ≫ f = f ≫ 𝟙 _
      exact (Category.id_comp f).trans (Category.comp_id f).symm)
  have hT : T.Exact := (ShortComplex.exact_iff_of_iso e).mpr
    (CategoryTheory.exact_d_f f)
  exact (HomologicalComplex.exactAt_iff' QComplex (n + 2) (n + 1) n
    (by simp) (by simp)).mpr hT

private abbrev Qπ : QComplex ⟶ (ChainComplex.single₀ C).obj N :=
  (ChainComplex.toSingle₀Equiv QComplex N).symm
    ⟨quotient, (congrArg (fun d : Projective.syzygies quotient ⟶ Z => d ≫ quotient)
      Q_d_one_zero).trans (QNext quotient).2.2⟩

private lemma Qπ_zero : Qπ.f 0 = quotient :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

private instance : QuasiIso Qπ := by
  refine ⟨fun n => ?_⟩
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · dsimp
      refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
        ⟨CategoryTheory.exact_d_f quotient, by dsimp; infer_instance⟩
      exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [QComplex])
        (Qπ_zero.symm.trans (Category.comp_id (Qπ.f 0)).symm)
    all_goals rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt']
    · exact Q_exact_succ n
    · apply ChainComplex.exactAt_succ_single_obj

private abbrev Q : ProjectiveResolution N where
  complex := QComplex
  π := Qπ

private abbrev Qd₁ : Projective.syzygies quotient ⟶ Z := Q.complex.d 1 0

private abbrev two : Z ⟶ Z := (2 : ℤ) • 𝟙 Z
private abbrev K : ChainComplex C ℕ :=
  ChainComplex.of (fun _ => Z) (fun n => if n = 0 then two else 0)
    (by intro n; simp)

private lemma K_d_one_zero : K.d 1 0 = two := by
  simp [K, ChainComplex.of.d]

private lemma two_apply (z : ℤ) : two.hom z = 2 * z := by
  change (2 : ℤ) • z = 2 * z
  exact zsmul_eq_mul _ _

private lemma K_augmentation_zero : K.d 1 0 ≫ quotient = 0 := by
  change (two ≫ quotient : Z ⟶ N) = 0
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change quotient.hom (two.hom z) = 0
  rw [two_apply, quotient_apply, Int.cast_mul]
  rw [show ((2 : ℤ) : ZMod 2) = 0 from by decide, zero_mul]

private abbrev ε : K ⟶ (ChainComplex.single₀ C).obj N :=
  (ChainComplex.toSingle₀Equiv K N).symm ⟨quotient, K_augmentation_zero⟩

private lemma ε_zero : ε.f 0 = quotient :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

private lemma K_projective (n : ℕ) : Projective (K.X n) := by
  change Projective Z
  infer_instance

private abbrev lift : K ⟶ Q.complex :=
  ProjectiveResolution.liftFromComplex (𝟙 N) K ε Q K_projective

private abbrev lift₀ : Z ⟶ Z := lift.f 0
private abbrev lift₁ : Z ⟶ Projective.syzygies quotient := lift.f 1

private lemma lift_zero_quotient :
    (lift₀.hom (1 : ℤ) : ZMod 2) = 1 := by
  let q₀ : Z ⟶ N := Q.π.f 0
  let ε₀ : Z ⟶ N := ε.f 0
  have hq : q₀ = quotient := Qπ_zero
  have hε : ε₀ = quotient := ε_zero
  have h : lift₀ ≫ q₀ = ε₀ ≫ 𝟙 N :=
    ProjectiveResolution.liftFromComplex_f_zero_comp (𝟙 N) K ε Q K_projective
  rw [hq, hε, Category.comp_id] at h
  have hv := ConcreteCategory.congr_hom h (1 : ℤ)
  change quotient.hom (lift₀.hom (1 : ℤ)) = quotient.hom (1 : ℤ) at hv
  exact (quotient_apply (lift₀.hom (1 : ℤ))).symm.trans
    (hv.trans ((quotient_apply (1 : ℤ)).trans Int.cast_one))

private lemma lift_zero_nonzero : lift₀.hom (1 : ℤ) ≠ 0 := by
  intro h
  have hh := lift_zero_quotient
  rw [h, Int.cast_zero] at hh
  exact (by decide : (0 : ZMod 2) ≠ 1) hh

private lemma lift_one_boundary :
    Qd₁.hom (lift₁.hom (1 : ℤ)) =
      2 * lift₀.hom (1 : ℤ) := by
  let dK : Z ⟶ Z := K.d 1 0
  have hdK : dK = two := K_d_one_zero
  have h : lift₁ ≫ Qd₁ = dK ≫ lift₀ := lift.comm 1 0
  rw [hdK] at h
  have hv := ConcreteCategory.congr_hom h (1 : ℤ)
  change Qd₁.hom (lift₁.hom (1 : ℤ)) = lift₀.hom (two.hom (1 : ℤ)) at hv
  rw [two_apply, mul_one] at hv
  have htwo : lift₀.hom (2 : ℤ) = (2 : ℤ) * lift₀.hom (1 : ℤ) := by
    simpa only [smul_eq_mul, mul_one] using lift₀.hom.map_smul (2 : ℤ) (1 : ℤ)
  exact hv.trans htwo

example : (K.d 1 0).hom (1 : ℤ) = 2 ∧ K.d 1 0 ≠ 0 := by
  constructor
  · rw [K_d_one_zero, two_apply]
    norm_num
  · intro h
    have hh := ConcreteCategory.congr_hom h (1 : ℤ)
    rw [K_d_one_zero] at hh
    change two.hom (1 : ℤ) = 0 at hh
    rw [two_apply] at hh
    norm_num at hh

example : (lift₀.hom (1 : ℤ) : ZMod 2) = 1 := lift_zero_quotient

example : Qd₁.hom (lift₁.hom (1 : ℤ)) =
    2 * lift₀.hom (1 : ℤ) := lift_one_boundary

example : lift₁.hom (1 : ℤ) ≠ 0 := by
  intro h
  have hh := lift_one_boundary
  rw [h, map_zero] at hh
  exact (mul_ne_zero (by norm_num : (2 : ℤ) ≠ 0) lift_zero_nonzero) hh.symm

private abbrev a : Q.complex ⟶ Q.complex := 𝟙 Q.complex
private abbrev b : Q.complex ⟶ Q.complex := (3 : ℤ) • 𝟙 Q.complex

private lemma same_augmentation : a ≫ Q.π = b ≫ Q.π := by
  apply HomologicalComplex.hom_ext
  intro n
  cases n with
  | zero =>
    change (𝟙 Z : Z ⟶ Z) ≫ quotient = ((3 : ℤ) • 𝟙 Z) ≫ quotient
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change quotient.hom z = quotient.hom (3 * z)
    rw [quotient_apply, quotient_apply, Int.cast_mul]
    rw [show ((3 : ℤ) : ZMod 2) = 1 from by decide, one_mul]
  | succ n =>
    exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 N
      (n + 1) (by omega)).eq_of_tgt _ _

private abbrev H : Homotopy a b :=
  ChainComplex.projectiveHomotopyOfCompQuasiIso Q.π inferInstance a b same_augmentation

private abbrev H₀ : Z ⟶ Projective.syzygies quotient := H.hom 0 1

private lemma H_boundary : H.hom 0 1 ≫ Q.complex.d 1 0 = (-2 : ℤ) • 𝟙 Z := by
  have h := H.comm 0
  rw [dNext_eq_zero H.hom 0 (by simp),
    prevD_eq H.hom (by simp : (ComplexShape.down ℕ).Rel 1 0), zero_add] at h
  have h₀ : (𝟙 Z : Z ⟶ Z) = H₀ ≫ Qd₁ + (3 : ℤ) • 𝟙 Z := h
  change H₀ ≫ Qd₁ = (-2 : ℤ) • 𝟙 Z
  calc
    H₀ ≫ Qd₁ = (𝟙 Z : Z ⟶ Z) - (3 : ℤ) • 𝟙 Z :=
      (eq_sub_iff_add_eq).mpr h₀.symm
    _ = (-2 : ℤ) • 𝟙 Z := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      change z - 3 * z = -2 * z
      ring

example : a ≠ b := by
  intro h
  have h0 := HomologicalComplex.congr_hom h 0
  have hv := ConcreteCategory.congr_hom h0 (1 : ℤ)
  change (1 : ℤ) = 3 at hv
  norm_num at hv

example : Qd₁.hom (H₀.hom (1 : ℤ)) = -2 := by
  have h₀ : H₀ ≫
      Qd₁ = (-2 : ℤ) • 𝟙 Z := H_boundary
  have h := ConcreteCategory.congr_hom h₀ (1 : ℤ)
  change Qd₁.hom
    (H₀.hom (1 : ℤ)) = (-2 : ℤ) • (1 : ℤ) at h
  exact h.trans (by decide : (-2 : ℤ) • (1 : ℤ) = (-2 : ℤ))

example : H₀.hom (1 : ℤ) ≠ 0 := by
  intro h
  have h₀ : H₀ ≫
      Qd₁ = (-2 : ℤ) • 𝟙 Z := H_boundary
  have hh := ConcreteCategory.congr_hom h₀ (1 : ℤ)
  change Qd₁.hom
    (H₀.hom (1 : ℤ)) = (-2 : ℤ) • (1 : ℤ) at hh
  rw [h, map_zero] at hh
  norm_num at hh

end ProjectiveBoundaryLiftTests
