/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologySequenceMiddleComparison
public import MathlibExt.Algebra.Homology.PartialTotalStep
public import MathlibExt.Algebra.Homology.PartialTotalRowHomologyNaturality

/-!
# Finite-column quasi-isomorphism comparison for partial totals

A bicomplex morphism that is a quasi-isomorphism on the rows through a finite
cutoff induces a quasi-isomorphism on the original partial total at that cutoff.
The signed total-row homology coordinate transfers each row hypothesis, while
the actual zero and successor short exact sequences give induction on columns.

Only finitely many row hypotheses are used. The bicomplex map may fail to be
monic or epic, and no comparison isomorphism or preservation of infinite sums
is an input. The induced homology isomorphism is the native `isoOfQuasiIsoAt`
of the original `partialTotalHom` map.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

/-- The actual total-row map is a quasi-isomorphism when its original row map
is one. The signed homology chart retains both original indices. -/
theorem quasiIso_totalRowMap (φ : K ⟶ L) (p : ℕ) (hφ : QuasiIso (φ.f p)) :
    QuasiIso (totalRowMap φ p) := by
  letI : QuasiIso (φ.f p) := hφ
  rw [HomologicalComplex.quasiIso_iff]
  intro n
  by_cases hn : p ≤ n
  · have hpn : p + (n - p) = n := Nat.add_sub_of_le hn
    rw [HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap, ← hpn]
    haveI : IsIso (HomologicalComplex.homologyMap (totalRowMap φ p) (p + (n - p)) ≫
        (L.totalRowHomologyIso p (n - p)).hom) := by
      rw [totalRowHomologyIso_hom_naturality φ p (n - p)]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (L.totalRowHomologyIso p (n - p)).hom
  · have hn' : n < p := Nat.lt_of_not_ge hn
    have hK : (K.totalRow p).ExactAt n :=
      HomologicalComplex.ExactAt.of_isZero (K.totalRow_isZero_X p n hn')
    have hL : (L.totalRow p).ExactAt n :=
      HomologicalComplex.ExactAt.of_isZero (L.totalRow_isZero_X p n hn')
    exact (HomologicalComplex.quasiIsoAt_iff_exactAt (totalRowMap φ p) n hK).2 hL

/-- Quasi-isomorphisms of the finitely many original rows through `N` earn a
quasi-isomorphism of the actual partial-total morphism at `N`. -/
theorem quasiIso_partialTotalHom_of_rows (φ : K ⟶ L) (N : ℕ)
    (hφ : ∀ p : ℕ, p ≤ N → QuasiIso (φ.f p)) : QuasiIso (K.partialTotalHom φ N) := by
  revert hφ
  induction N with
  | zero =>
      intro hφ
      haveI : QuasiIso (totalRowMap φ 0) := quasiIso_totalRowMap φ 0 (hφ 0 le_rfl)
      haveI : QuasiIso (partialTotalStepShortComplexMap φ 0).τ₁ := by
        haveI : IsIso (partialTotalStepShortComplexMap φ 0).τ₁ := by
          change IsIso (0 : (0 : ChainComplex C ℕ) ⟶ 0)
          exact ⟨⟨0, (isZero_zero (ChainComplex C ℕ)).eq_of_src _ _,
            (isZero_zero (ChainComplex C ℕ)).eq_of_src _ _⟩⟩
        infer_instance
      haveI : QuasiIso (partialTotalStepShortComplexMap φ 0).τ₃ := by
        change QuasiIso (totalRowMap φ 0)
        infer_instance
      have h := HomologicalComplex.HomologySequence.quasiIso_τ₂
        (partialTotalStepShortComplexMap φ 0)
        (K.partialTotalStepShortExact 0) (L.partialTotalStepShortExact 0)
        inferInstance inferInstance
      change QuasiIso (K.partialTotalHom φ 0) at h
      exact h
  | succ N ih =>
      intro hφ
      haveI : QuasiIso (K.partialTotalHom φ N) :=
        ih (fun p hp ↦ hφ p (hp.trans (Nat.le_succ N)))
      haveI : QuasiIso (totalRowMap φ (N + 1)) :=
        quasiIso_totalRowMap φ (N + 1) (hφ (N + 1) le_rfl)
      haveI : QuasiIso (partialTotalStepShortComplexMap φ (N + 1)).τ₁ := by
        change QuasiIso (K.partialTotalHom φ N)
        infer_instance
      haveI : QuasiIso (partialTotalStepShortComplexMap φ (N + 1)).τ₃ := by
        change QuasiIso (totalRowMap φ (N + 1))
        infer_instance
      have h := HomologicalComplex.HomologySequence.quasiIso_τ₂
        (partialTotalStepShortComplexMap φ (N + 1))
        (K.partialTotalStepShortExact (N + 1)) (L.partialTotalStepShortExact (N + 1))
        inferInstance inferInstance
      change QuasiIso (K.partialTotalHom φ (N + 1)) at h
      exact h

end HomologicalComplex₂
