/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.OppositePageDifferential
public import MathlibExt.Algebra.Homology.SpectralObject.OppositeIndexMaps
public import MathlibExt.Algebra.Homology.ShortComplex.OppositeHomologyData

/-!
# Successor homology of opposite native page charts

The left-homology datum of a reversed page compares with the opposite
right-homology datum of the original page. Endpoint enlargement maps
determine the cycle and homology comparison squares.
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
/-- Opposite page maps commute with the successor homology isomorphisms
at every position. -/
theorem opSpectralSequencePageIso_comm
    (r r' : ℤ) (pq : K) (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    HomologicalComplex.homologyMap (opSpectralSequencePageIso data X r hr).hom pq ≫
        (((X.spectralSequence data).op).iso r r' pq hrr' hr).hom =
      ((X.op.spectralSequence data.op).iso r r' pq hrr' hr).hom ≫
        (opSpectralSequencePageIso data X r' (by omega)).hom.f pq := by
  have hr' : r₀ ≤ r' := by omega
  let a₀ := data.i₀ r' pq hr'
  let a₁ := data.i₀ r pq hr
  let b := data.i₁ pq
  let d := data.i₂ pq
  let e₀ := data.i₃ r pq hr
  let e₁ := data.i₃ r' pq hr'
  let n := data.deg pq
  have h₀ : a₀ ≤ a₁ := data.i₀_le r r' pq hrr' hr
  have h₁ : a₁ ≤ b := data.le₀₁ r pq hr
  have h₂ : b ≤ d := data.le₁₂ pq
  have h₃ : d ≤ e₀ := data.le₂₃ r pq hr
  have h₄ : e₀ ≤ e₁ := data.i₃_le r r' pq hrr' hr
  let hO := X.spectralSequenceHomologyData data r r' hrr' hr
    ((c r).prev pq) pq ((c r).next pq) rfl rfl a₀ a₁ b d e₀ e₁
    rfl rfl rfl rfl rfl rfl (n - 1) n (n + 1) rfl (by omega) rfl
  let hN := X.op.spectralSequenceHomologyData data.op r r' hrr' hr
    ((c r).symm.prev pq) pq ((c r).symm.next pq) rfl rfl
    (e₁ : Iᵒᵈ) (e₀ : Iᵒᵈ) (d : Iᵒᵈ) (b : Iᵒᵈ) (a₁ : Iᵒᵈ) (a₀ : Iᵒᵈ)
    rfl rfl rfl rfl rfl rfl (-(n + 1)) (-n) (-(n - 1)) rfl (by omega) (by omega)
  let pO := X.spectralSequencePageXIso data r hr pq a₁ b d e₀
    rfl rfl rfl rfl (n - 1) n (n + 1) rfl (by omega) rfl
  let pN := X.op.spectralSequencePageXIso data.op r hr pq
    (e₀ : Iᵒᵈ) (d : Iᵒᵈ) (b : Iᵒᵈ) (a₁ : Iᵒᵈ)
    rfl rfl rfl rfl (-(n + 1)) (-n) (-(n - 1)) rfl (by omega) (by omega)
  let pO' := X.spectralSequencePageXIso data r' hr' pq a₀ b d e₁
    rfl rfl rfl rfl (n - 1) n (n + 1) rfl (by omega) rfl
  let pN' := X.op.spectralSequencePageXIso data.op r' hr' pq
    (e₁ : Iᵒᵈ) (d : Iᵒᵈ) (b : Iᵒᵈ) (a₀ : Iᵒᵈ)
    rfl rfl rfl rfl (-(n + 1)) (-n) (-(n - 1)) rfl (by omega) (by omega)
  let k : hN.left.K ≅ Opposite.op hO.right.Q :=
    opEIso (homOfLE h₁) (homOfLE h₂) (homOfLE (h₃.trans h₄))
      (n - 1) n (n + 1) (by omega) rfl X
  let q : hN.left.H ≅ Opposite.op hO.right.H :=
    opEIso (homOfLE (h₀.trans h₁)) (homOfLE h₂) (homOfLE (h₃.trans h₄))
      (n - 1) n (n + 1) (by omega) rfl X
  let m := (HomologicalComplex.shortComplexFunctor Cᵒᵖ (c r).symm pq).map
    (opSpectralSequencePageIso data X r hr).hom
  have hχ : (opSpectralSequencePageXIso data X r hr pq).hom ≫ pO.inv.op =
      pN.hom ≫ (opEIso (homOfLE h₁) (homOfLE h₂) (homOfLE h₃)
        (n - 1) n (n + 1) (by omega) rfl X).hom :=
    opSpectralSequencePageXIso_presented data X r hr pq a₁ b d e₀
      rfl rfl rfl rfl (n - 1) n (n + 1) rfl (by omega) rfl
  have hi : k.hom ≫ hO.right.op.i = hN.left.i ≫ m.τ₂ := by
    apply (cancel_mono pO.inv.op).1
    change (k.hom ≫ (pO.hom ≫ X.mapFourδ₄Toδ₃' a₁ b d e₀ e₁
        h₁ h₂ h₃ h₄ (n - 1) n (n + 1) (by omega) rfl).op) ≫ pO.inv.op =
      ((X.op.mapFourδ₁Toδ₀' (e₁ : Iᵒᵈ) (e₀ : Iᵒᵈ) (d : Iᵒᵈ)
        (b : Iᵒᵈ) (a₁ : Iᵒᵈ) h₄ h₃ h₂ h₁
        (-(n + 1)) (-n) (-(n - 1)) (by omega) (by omega) ≫ pN.inv) ≫
          (opSpectralSequencePageXIso data X r hr pq).hom) ≫ pO.inv.op
    simp only [op_comp, Category.assoc]
    rw [(pO.op).hom_inv_id, Category.comp_id, hχ, Iso.inv_hom_id_assoc pN]
    exact (op_mapFourδ₄Toδ₃' a₁ b d e₀ e₁ h₁ h₂ h₃ h₄
      (n - 1) n (n + 1) (by omega) rfl X).symm
  have hp : hN.left.π ≫ q.hom = k.hom ≫ hO.right.op.π := by
    change X.op.mapFourδ₄Toδ₃' (e₁ : Iᵒᵈ) (d : Iᵒᵈ) (b : Iᵒᵈ)
        (a₁ : Iᵒᵈ) (a₀ : Iᵒᵈ) (h₃.trans h₄) h₂ h₁ h₀
        (-(n + 1)) (-n) (-(n - 1)) (by omega) (by omega) ≫ q.hom =
      k.hom ≫ (X.mapFourδ₁Toδ₀' a₀ a₁ b d e₁ h₀ h₁ h₂ (h₃.trans h₄)
        (n - 1) n (n + 1) (by omega) rfl).op
    exact op_mapFourδ₁Toδ₀' a₀ a₁ b d e₁ h₀ h₁ h₂ (h₃.trans h₄)
      (n - 1) n (n + 1) (by omega) rfl X
  let γ : ShortComplex.LeftHomologyMapData m hN.left hO.right.op :=
    { φK := k.hom
      φH := q.hom
      commi := hi
      commπ := hp
      commf' := by
        apply (cancel_mono hO.right.op.i).1
        rw [Category.assoc, hi, ← Category.assoc,
          ShortComplex.LeftHomologyData.f'_i, Category.assoc,
          ShortComplex.LeftHomologyData.f'_i]
        exact m.comm₁₂.symm }
  have hg := γ.homologyMap_comm
  have hχ' : (opSpectralSequencePageXIso data X r' hr' pq).hom ≫ pO'.inv.op =
      pN'.hom ≫ q.hom :=
    opSpectralSequencePageXIso_presented data X r' hr' pq a₀ b d e₁
      rfl rfl rfl rfl (n - 1) n (n + 1) rfl (by omega) rfl
  have hO' : pO' = Iso.refl _ := by
    simp only [pO', spectralSequencePageXIso, SpectralSequence.pageXIso, eqToIso_refl]
  have hsO : (X.spectralSequence data).iso r r' pq hrr' hr = hO.right.homologyIso := by
    rw [X.spectralSequence_iso data r r' hrr' hr ((c r).prev pq) pq ((c r).next pq)
      rfl rfl a₀ a₁ b d e₀ e₁ rfl rfl rfl rfl rfl rfl
      (n - 1) n (n + 1) rfl (by omega) rfl]
    simp only [HomologicalComplex.homologyIsoSc'_eq_refl, Iso.refl_trans, hO', Iso.trans_refl]
    exact (X.spectralSequenceHomologyData_right_homologyIso_eq_left_homologyIso data
      r r' hrr' hr ((c r).prev pq) pq ((c r).next pq) rfl rfl
      a₀ a₁ b d e₀ e₁ rfl rfl rfl rfl rfl rfl
      (n - 1) n (n + 1) rfl (by omega) rfl).symm
  have hsN : (X.op.spectralSequence data.op).iso r r' pq hrr' hr =
      hN.left.homologyIso ≪≫ pN'.symm := by
    simpa only [HomologicalComplex.homologyIsoSc'_eq_refl, Iso.refl_trans] using
      X.op.spectralSequence_iso data.op r r' hrr' hr
        ((c r).symm.prev pq) pq ((c r).symm.next pq) rfl rfl
        (e₁ : Iᵒᵈ) (e₀ : Iᵒᵈ) (d : Iᵒᵈ) (b : Iᵒᵈ) (a₁ : Iᵒᵈ) (a₀ : Iᵒᵈ)
        rfl rfl rfl rfl rfl rfl (-(n + 1)) (-n) (-(n - 1)) rfl (by omega) (by omega)
  rw [hO', Iso.refl_inv, op_id, Category.comp_id] at hχ'
  change ShortComplex.homologyMap m ≫
      (((X.spectralSequence data).page r hr).sc pq).homologyOpIso.hom ≫
        ((X.spectralSequence data).iso r r' pq hrr' hr).inv.op =
    ((X.op.spectralSequence data.op).iso r r' pq hrr' hr).hom ≫
      (opSpectralSequencePageXIso data X r' hr' pq).hom
  rw [hsO, hsN, Iso.trans_hom, Iso.symm_hom, hχ']
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← hO.right.op_homologyIso_hom]
  exact hg

/-- The opposite page isomorphisms identify the full spectral sequences. -/
def opSpectralSequenceIso : X.op.spectralSequence data.op ≅ (X.spectralSequence data).op := by
  let φ : X.op.spectralSequence data.op ⟶ (X.spectralSequence data).op :=
    { hom r hr := (opSpectralSequencePageIso data X r hr).hom
      comm r r' pq hrr' hr := opSpectralSequencePageIso_comm data X r r' pq hrr' hr }
  letI : ∀ (r : ℤ) (hr : r₀ ≤ r), IsIso (φ.hom r hr) :=
    fun r hr => (opSpectralSequencePageIso data X r hr).isIso_hom
  letI : IsIso φ := by exact CategoryTheory.SpectralSequence.isIso_of_isIso_hom φ
  exact asIso φ

/-- Each component of the full comparison is the opposite page-object chart. -/
@[simp]
theorem opSpectralSequenceIso_hom_f (r : ℤ) (hr : r₀ ≤ r) (pq : K) :
    ((opSpectralSequenceIso data X).hom.hom r hr).f pq =
      (opSpectralSequencePageXIso data X r hr pq).hom := rfl

/-- The full opposite comparison is natural for the same original
spectral-object maps and their actual native full sequence maps. -/
@[reassoc]
theorem opSpectralSequenceIso_naturality {Y : SpectralObject C I}
    [Y.HasSpectralSequence data] (φ : X ⟶ Y) :
    (opMap φ).spectralSequenceMap data.op ≫ (opSpectralSequenceIso data X).hom =
      (opSpectralSequenceIso data Y).hom ≫
        CategoryTheory.SpectralSequence.opMap (φ.spectralSequenceMap data) := by
  apply CategoryTheory.SpectralSequence.hom_ext
  intro r hr
  apply HomologicalComplex.Hom.ext
  funext pq
  exact opSpectralSequencePageXIso_naturality data φ r hr pq

end CategoryTheory.Abelian.SpectralObject
