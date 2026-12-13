/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.OppositePsi
public import MathlibExt.Algebra.Homology.SpectralObject.OppositeSpectralSequenceChart

/-!
# Differential compatibility of opposite native page charts

Interval presentations identify the page-object chart with the opposite
interval-homology chart. These comparisons commute with the page differentials.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uI uK

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} [Preorder I] {K : Type uK}
  {c : ℤ → ComplexShape K} {r₀ : ℤ}
  (data : SpectralSequenceDataCore I c r₀)
  (X : SpectralObject C I) [X.HasSpectralSequence data]

unseal spectralSequence in
/-- Every native interval presentation of the opposite page-object chart
is the actual opposite interval-homology chart at the same original degree. -/
theorem opSpectralSequencePageXIso_presented (r : ℤ) (hr : r₀ ≤ r) (pq : K)
    (i₀ i₁ i₂ i₃ : I) (h₀ : i₀ = data.i₀ r pq hr) (h₁ : i₁ = data.i₁ pq)
    (h₂ : i₂ = data.i₂ pq) (h₃ : i₃ = data.i₃ r pq hr)
    (n₀ n₁ n₂ : ℤ) (h : n₁ = data.deg pq)
    (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂) :
    (opSpectralSequencePageXIso data X r hr pq).hom ≫
        (X.spectralSequencePageXIso data r hr pq i₀ i₁ i₂ i₃ h₀ h₁ h₂ h₃
          n₀ n₁ n₂ h hn₁ hn₂).inv.op =
      (X.op.spectralSequencePageXIso data.op r hr pq
          (i₃ : Iᵒᵈ) (i₂ : Iᵒᵈ) (i₁ : Iᵒᵈ) (i₀ : Iᵒᵈ)
          h₃ h₂ h₁ h₀ (-n₂) (-n₁) (-n₀)
          (by change -n₁ = -data.deg pq; rw [h]) (by omega) (by omega)).hom ≫
        (opEIso (homOfLE (data.le₀₁' r hr pq h₀ h₁))
          (homOfLE (data.le₁₂' pq h₁ h₂)) (homOfLE (data.le₂₃' r hr pq h₂ h₃))
          n₀ n₁ n₂ hn₁ hn₂ X).hom := by
  subst h₀ h₁ h₂ h₃ h
  obtain rfl : n₀ = data.deg pq - 1 := by omega
  obtain rfl : n₂ = data.deg pq + 1 := by omega
  simp only [opSpectralSequencePageXIso, opEIso, opShortComplexIso,
    opPageDefiningShortComplexIso, spectralSequencePageXIso, SpectralSequence.pageXIso,
    Functor.mapIso_hom, eqToHom_map, Iso.trans_hom, Iso.symm_hom, Iso.op_hom,
    eqToIso_refl, Iso.refl_hom, Iso.refl_inv, op_id, Category.comp_id, Category.assoc]
  rw [← Category.assoc, eqToHom_trans]

unseal spectralSequence in
/-- Opposite page-object charts commute with the reversed page differential
at every position. -/
theorem opSpectralSequencePageXIso_d (r : ℤ) (hr : r₀ ≤ r) (pq pq' : K) :
    (opSpectralSequencePageXIso data X r hr pq).hom ≫
        (((X.spectralSequence data).op).page r hr).d pq pq' =
      ((X.op.spectralSequence data.op).page r hr).d pq pq' ≫
        (opSpectralSequencePageXIso data X r hr pq').hom := by
  by_cases hpq : (c r).Rel pq' pq
  · let i₀ := data.i₀ r pq hr
    let i₁ := data.i₁ pq
    let i₂ := data.i₀ r pq' hr
    let i₃ := data.i₁ pq'
    let i₄ := data.i₂ pq'
    let i₅ := data.i₃ r pq' hr
    let f₁ : i₀ ⟶ i₁ := homOfLE (data.le₀₁ r pq hr)
    let f₂ : i₁ ⟶ i₂ := homOfLE
      (data.le₁₂' pq rfl (data.hc₀₂ r pq' pq hpq hr))
    let f₃ : i₂ ⟶ i₃ := homOfLE (data.le₀₁ r pq' hr)
    let f₄ : i₃ ⟶ i₄ := homOfLE (data.le₁₂ pq')
    let f₅ : i₄ ⟶ i₅ := homOfLE (data.le₂₃ r pq' hr)
    let n := data.deg pq'
    have hn : data.deg pq = n + 1 := (data.hc r pq' pq hpq hr).symm
    let a := X.spectralSequencePageXIso data r hr pq' i₂ i₃ i₄ i₅
      rfl rfl rfl rfl (n - 1) n (n + 1) rfl (by omega) rfl
    let b := X.spectralSequencePageXIso data r hr pq i₀ i₁ i₂ i₃
      rfl rfl (data.hc₀₂ r pq' pq hpq hr) (data.hc₁₃ r pq' pq hpq hr)
      n (n + 1) (n + 2) hn.symm rfl (by omega)
    let a' := X.op.spectralSequencePageXIso data.op r hr pq
      (i₃ : Iᵒᵈ) (i₂ : Iᵒᵈ) (i₁ : Iᵒᵈ) (i₀ : Iᵒᵈ)
      (data.hc₁₃ r pq' pq hpq hr) (data.hc₀₂ r pq' pq hpq hr) rfl rfl
      (-(n + 2)) (-(n + 1)) (-n) (by change -(n + 1) = -data.deg pq; rw [hn])
      (by omega) (by omega)
    let b' := X.op.spectralSequencePageXIso data.op r hr pq'
      (i₅ : Iᵒᵈ) (i₄ : Iᵒᵈ) (i₃ : Iᵒᵈ) (i₂ : Iᵒᵈ)
      rfl rfl rfl rfl (-(n + 1)) (-n) (-(n - 1)) rfl (by omega) (by omega)
    have hχ₀ : (opSpectralSequencePageXIso data X r hr pq).hom ≫ b.inv.op =
        a'.hom ≫ (opEIso f₁ f₂ f₃ n (n + 1) (n + 2) rfl (by omega) X).hom :=
      opSpectralSequencePageXIso_presented data X r hr pq i₀ i₁ i₂ i₃
        rfl rfl (data.hc₀₂ r pq' pq hpq hr) (data.hc₁₃ r pq' pq hpq hr)
        n (n + 1) (n + 2) hn.symm rfl (by omega)
    have hχ₁ : (opSpectralSequencePageXIso data X r hr pq').hom ≫ a.inv.op =
        b'.hom ≫ (opEIso f₃ f₄ f₅ (n - 1) n (n + 1) (by omega) rfl X).hom :=
      opSpectralSequencePageXIso_presented data X r hr pq' i₂ i₃ i₄ i₅
        rfl rfl rfl rfl (n - 1) n (n + 1) rfl (by omega) rfl
    have hd := X.spectralSequence_page_d_eq data r hr pq' pq hpq f₁ f₂ f₃ f₄ f₅
      rfl rfl rfl rfl rfl rfl (n - 1) n (n + 1) (n + 2) rfl (by omega) rfl (by omega)
    have hd' := X.op.spectralSequence_page_d_eq data.op r hr pq pq' hpq
      ((orderDualEquivalence I).inverse.map f₅.op)
      ((orderDualEquivalence I).inverse.map f₄.op)
      ((orderDualEquivalence I).inverse.map f₃.op)
      ((orderDualEquivalence I).inverse.map f₂.op)
      ((orderDualEquivalence I).inverse.map f₁.op)
      rfl rfl (data.hc₁₃ r pq' pq hpq hr) (data.hc₀₂ r pq' pq hpq hr) rfl rfl
      (-(n + 2)) (-(n + 1)) (-n) (-(n - 1))
      (by change -(n + 1) = -data.deg pq; rw [hn])
      (by omega) (by omega) (by omega)
    apply (cancel_mono a.inv.op).1
    change ((opSpectralSequencePageXIso data X r hr pq).hom ≫
        (((X.spectralSequence data).page r hr).d pq' pq).op) ≫ a.inv.op = _
    rw [hd, op_comp, op_comp]
    simp only [Category.assoc]
    rw [(a.op).hom_inv_id, Category.comp_id, reassoc_of% hχ₀, hd']
    simp only [Category.assoc]
    rw [hχ₁, Iso.inv_hom_id_assoc b']
    rw [op_d f₁ f₂ f₃ f₄ f₅ (n - 1) n (n + 1) (n + 2) (by omega) rfl (by omega) X]
  · rw [HomologicalComplex.shape _ _ _ hpq,
      HomologicalComplex.shape _ _ _ hpq, comp_zero, zero_comp]

/-- Opposite page-object charts identify the two page complexes. -/
def opSpectralSequencePageIso (r : ℤ) (hr : r₀ ≤ r) :
    (X.op.spectralSequence data.op).page r hr ≅ ((X.spectralSequence data).op).page r hr :=
  HomologicalComplex.Hom.isoOfComponents (fun pq => opSpectralSequencePageXIso data X r hr pq)
    (fun pq pq' _ => opSpectralSequencePageXIso_d data X r hr pq pq')

end CategoryTheory.Abelian.SpectralObject
