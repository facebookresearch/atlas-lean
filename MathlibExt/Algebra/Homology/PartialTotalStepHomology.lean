/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Algebra.Homology.PartialTotalStep
public import MathlibExt.Algebra.Homology.SpectralSequence.IncreasingHomologicalCore
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

/-!
# Mapping-cone homology of partial-total steps

At bidegree (p, q), the increasing homological core uses the pth
filtration-step mapping cone in cochain degree -p - q. Its homology
is identified with homology of the signed row in chain degree p + q.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

variable (B : HomologicalComplex₂ C (ComplexShape.down ℕ)
  (ComplexShape.down ℕ))

/-- The cochain degree selected by the increasing homological core at
bidegree `(p,q)` is minus the chain total degree `p+q`. -/
theorem coreE₁IncreasingHomologicalNat_deg_eq (p q : ℕ) :
    (CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat).deg
        (p, q) =
      -((p + q : ℕ) : ℤ) := by
  change -(p : ℤ) - (q : ℤ) = -((p + q : ℕ) : ℤ)
  omega

/-- The homology object selected by the increasing core from the mapping
cone of the `p`th filtration step.  This is not yet packaged as a spectral
page. -/
noncomputable abbrev partialTotalStepE₁Homology (p q : ℕ) : C :=
  (CochainComplex.mappingCone
      (B.partialTotalStepCochainShortComplex p).f).homology
    ((CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat).deg
      (p, q))

/-- The third object of the cochain filtration step is the signed row,
extended from chain degree `n` to cochain degree `-n`. -/
noncomputable def partialTotalStepCochainX₃Iso (p : ℕ) :
    (B.partialTotalStepCochainShortComplex p).X₃ ≅
      (B.totalRow p).extend ComplexShape.embeddingDownNat :=
  (ComplexShape.embeddingDownNat.extendFunctor C).mapIso
    (eqToIso (B.partialTotalStepShortComplex_X₃ p))

/-- The third leg of an extended filtration step, followed by its canonical
row coordinate, is the extension of the row quotient. -/
theorem partialTotalStepCochain_g_comp_X₃Iso_hom_heq (p : ℕ) :
    HEq
      ((B.partialTotalStepCochainShortComplex p).g ≫
        (B.partialTotalStepCochainX₃Iso p).hom)
      (HomologicalComplex.extendMap
        (B.partialTotalRowQuotient p) ComplexShape.embeddingDownNat) := by
  dsimp only [partialTotalStepCochainShortComplex,
    partialTotalStepCochainX₃Iso]
  rw [ShortComplex.map_g, Functor.mapIso_hom, eqToIso.hom, eqToHom_map]
  refine (comp_eqToHom_heq _ _).trans ?_
  cases p with
  | zero => rw [partialTotalStepShortComplex_g_zero]; rfl
  | succ m => rw [partialTotalStepShortComplex_g_succ]; rfl

/-- Let `K` and `T` be complexes of shape `ComplexShape.down ℕ` over an abelian
category `C`. For an equality `h : K = T`, `e = ComplexShape.embeddingDownNat` and
`n : ℕ`, the component at `e.f n` of `extendMap (eqToHom h) e` is heterogeneously
equal to `(T.extendXIso e rfl).inv`, and that of `extendMap (eqToHom h.symm) e` to
`(T.extendXIso e rfl).hom`. -/
private theorem extendMap_eqToHom_f_heq
    {K T : HomologicalComplex C (ComplexShape.down ℕ)} (h : K = T) (n : ℕ) :
    HEq ((HomologicalComplex.extendMap (eqToHom h) ComplexShape.embeddingDownNat).f
        (ComplexShape.embeddingDownNat.f n))
      (T.extendXIso ComplexShape.embeddingDownNat (i := n)
        (i' := ComplexShape.embeddingDownNat.f n) rfl).inv ∧
    HEq ((HomologicalComplex.extendMap (eqToHom h.symm) ComplexShape.embeddingDownNat).f
        (ComplexShape.embeddingDownNat.f n))
      (T.extendXIso ComplexShape.embeddingDownNat (i := n)
        (i' := ComplexShape.embeddingDownNat.f n) rfl).hom := by
  subst h
  let e := ComplexShape.embeddingDownNat
  have hK : (K.extend e).X (e.f n) = K.X n := by
    change HomologicalComplex.extend.X K (e.r (e.f n)) = K.X n
    rw [e.r_eq_some rfl]
    rfl
  have hIso : K.extendXIso e rfl = eqToIso hK := rfl
  simp only [eqToHom_refl, HomologicalComplex.extendMap_id, HomologicalComplex.id_f]
  rw [hIso, eqToIso.hom, eqToIso.inv]
  exact ⟨(eqToHom_heq_id_cod _ _ hK.symm).symm, (eqToHom_heq_id_dom _ _ hK).symm⟩

/-- Supported component of the inverse step-row cochain isomorphism. -/
theorem partialTotalStepCochainX₃Iso_inv_f_heq (p n : ℕ) :
    HEq ((B.partialTotalStepCochainX₃Iso p).inv.f
      (ComplexShape.embeddingDownNat.f n))
      ((B.totalRow p).extendXIso
        ComplexShape.embeddingDownNat (i := n)
          (i' := ComplexShape.embeddingDownNat.f n) rfl).hom :=
  (extendMap_eqToHom_f_heq (B.partialTotalStepShortComplex_X₃ p) n).2

/-- Supported component of the forward step-row cochain isomorphism. -/
theorem partialTotalStepCochainX₃Iso_hom_f_heq (p n : ℕ) :
    HEq ((B.partialTotalStepCochainX₃Iso p).hom.f
      (ComplexShape.embeddingDownNat.f n))
      ((B.totalRow p).extendXIso
        ComplexShape.embeddingDownNat (i := n)
          (i' := ComplexShape.embeddingDownNat.f n) rfl).inv :=
  (extendMap_eqToHom_f_heq (B.partialTotalStepShortComplex_X₃ p) n).1

/-- Mapping-cone homology of the `p`th filtration step in bidegree `(p,q)`
is canonically the homology of the signed `p`th row in total degree `p+q`.

At `p=0` this uses the zero-stage short exact sequence; at `p=m+1` it uses
the successor short exact sequence. -/
noncomputable def partialTotalStepE₁HomologyIso (p q : ℕ) :
    B.partialTotalStepE₁Homology p q ≅
      (B.totalRow p).homology (p + q) := by
  let S := B.partialTotalStepCochainShortComplex p
  let hS : S.ShortExact := B.partialTotalStepCochainShortExact p
  let desc := CochainComplex.mappingCone.descShortComplex S
  let _ : QuasiIso desc :=
    CochainComplex.mappingCone.quasiIso_descShortComplex hS
  have hdeg : ComplexShape.embeddingDownNat.f (p + q) =
      (CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat).deg
        (p, q) := by
    change -((p + q : ℕ) : ℤ) = -(p : ℤ) - (q : ℤ)
    omega
  exact asIso (HomologicalComplex.homologyMap desc
      ((CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat).deg
        (p, q))) ≪≫
    HomologicalComplex.homologyMapIso (B.partialTotalStepCochainX₃Iso p)
      ((CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat).deg
        (p, q)) ≪≫
    (B.totalRow p).extendHomologyIso ComplexShape.embeddingDownNat hdeg

/-- Mapping-cone homology of the `p`th filtration step in a chosen total
degree `n=p+q`. -/
noncomputable def partialTotalStepE₁HomologyIsoAt
    (p q n : ℕ) (h : p + q = n) :
    B.partialTotalStepE₁Homology p q ≅
      (B.totalRow p).homology n := by
  let S := B.partialTotalStepCochainShortComplex p
  let hS : S.ShortExact := B.partialTotalStepCochainShortExact p
  let desc := CochainComplex.mappingCone.descShortComplex S
  let _ : QuasiIso desc :=
    CochainComplex.mappingCone.quasiIso_descShortComplex hS
  have hdeg : ComplexShape.embeddingDownNat.f n =
      (CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat).deg
        (p, q) := by
    change -((n : ℕ) : ℤ) = -(p : ℤ) - (q : ℤ)
    omega
  exact asIso (HomologicalComplex.homologyMap desc
      ((CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat).deg
        (p, q))) ≪≫
    HomologicalComplex.homologyMapIso (B.partialTotalStepCochainX₃Iso p)
      ((CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat).deg
        (p, q)) ≪≫
    (B.totalRow p).extendHomologyIso ComplexShape.embeddingDownNat hdeg

end HomologicalComplex₂

end
