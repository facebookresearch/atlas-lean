/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Quotient.DoubleReflection
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

open CategoryTheory CategoryTheory.Limits Set Topology DoubleReflection

noncomputable section

local notation "inc(" A ")" =>
  TopCat.ofHom (ContinuousMap.mk (Subtype.val : ↥A → _) continuous_subtype_val)
local notation "Dbl(" A ")" => (pushout inc(A) inc(A) : TopCat)
local notation "L(" A ")" => pushout.inl inc(A) inc(A)
local notation "R(" A ")" => pushout.inr inc(A) inc(A)

-- The two origins are distinct but cannot be separated by disjoint neighborhoods.
example : let A := ({0}ᶜ : Set ℝ)
    L(A) (0 : ℝ) ≠ R(A) 0 ∧ ¬ Disjoint (𝓝 (L(A) (0 : ℝ))) (𝓝 (R(A) 0)) := by
  dsimp only
  simp only [ne_eq]
  rw [(identifications _ 0 0).1, DoubleReflection.disjoint_iff, closure_compl_singleton]
  simp

-- The reflection is the ordinary real line, with the identity coordinate on both sheets.
example : let A := ({0}ᶜ : Set ℝ)
    ∃ e : T2Quotient Dbl(A) ≃ₜ ℝ,
      (∀ x : ℝ, e (T2Quotient.mk (L(A) x)) = x) ∧
      ∀ x : ℝ, e (T2Quotient.mk (R(A) x)) = x := by
  dsimp only
  obtain ⟨e, hl, hr⟩ := reflection ({0}ᶜ : Set ℝ)
  generalize hC : closure ({0}ᶜ : Set ℝ) = C at e hl hr
  have hall : C = univ := hC.symm.trans (closure_compl_singleton 0)
  let f : Dbl(C) ⟶ TopCat.of ℝ := pushout.desc (𝟙 _) (𝟙 _) rfl
  have fl (x : ℝ) : f (L(C) x) = x :=
    ConcreteCategory.congr_hom (pushout.inl_desc (𝟙 _) (𝟙 _) (f := inc(C)) (g := inc(C)) rfl) x
  have eq (x : ℝ) : L(C) x = R(C) x := (identifications C x x).1.mpr ⟨rfl, hall ▸ trivial⟩
  let k : Dbl(C) ≃ₜ ℝ :=
    { toFun := f, invFun := L(C), right_inv := fl
      left_inv := by
        intro z
        rcases Types.eq_or_eq_of_isPushout ((IsPushout.of_hasPushout inc(C) inc(C)).map
          (forget TopCat)) z with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · change L(C) (f (L(C) x)) = L(C) x; rw [fl]
        · change L(C) (f (R(C) x)) = R(C) x; rw [← eq, fl]
      continuous_toFun := f.hom.continuous, continuous_invFun := (L(C)).hom.continuous }
  refine ⟨e.trans k, fun x ↦ ?_, fun x ↦ ?_⟩
  · change f (e _) = x; rw [hl, fl]
  · change f (e _) = x; rw [hr, ← eq, fl]

-- In contrast, gluing over (0,1) merges both endpoints in the reflection, but not a point at 2.
example : let A := Ioo (0 : ℝ) 1
    T2Quotient.mk (L(A) (0 : ℝ)) = T2Quotient.mk (R(A) 0) ∧
    T2Quotient.mk (L(A) (1 : ℝ)) = T2Quotient.mk (R(A) 1) ∧
    T2Quotient.mk (L(A) (2 : ℝ)) ≠ T2Quotient.mk (R(A) 2) := by
  dsimp only
  simp only [ne_eq]
  rw [(identifications _ 0 0).2, (identifications _ 1 1).2, (identifications _ 2 2).2,
    closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  norm_num

-- The compact interval with doubled origin is the known quasi-separation counterexample.
example : let I := Set.Icc (0 : ℝ) 1
    let p : I := ⟨0, by norm_num [I]⟩
    let A := ({p}ᶜ : Set I)
    ¬ QuasiSeparatedSpace Dbl(A) := by
  dsimp only
  rw [quasiSeparated_iff isOpen_compl_singleton, ← closure_eq_iff_isClosed, closure_compl_singleton]
  intro he
  have h := Set.ext_iff.mp he (0 : Set.Icc (0 : ℝ) 1)
  simp at h
