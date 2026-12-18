/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectHomology
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# A genuine outgoing Hom coefficient defect of the residue quotient

In ModuleCat.{0} ℤ let V₄=ZMod 4,V₈=ZMod 8 and q : V₈ ⟶ V₄ be the
original reduction map. It is epic. The ordinary additive Hom coefficient
F=Hom(V₄,−) takes values in AddCommGrpCat.{0}. Its image of q is not epic:
the identity of V₄ cannot lift through q, because the image of 1 under a
V₄→V₈ map is annihilated by 4 and therefore reduces to an even residue.

The actual outgoing-zero short complex V₈ --q→ V₄ --0→ V₄ is exact,
but its Hom coefficient image is nonexact. The constructed outgoing defect
is nonzero and its actual native homology model records this lifting obstruction.
No projectivity, exactness of the Hom coefficient or expected defect isomorphism is assumed.

Source: native residue reduction, ordinary preadditiveCoyoneda and outgoing defect homology.
-/

public section

namespace CategoryTheory.HomResidueOutgoingCoefficientDefect

open CategoryTheory CategoryTheory.Limits

/-- **The original residue objects are the actual integral modules of orders four and eight.**

In ModuleCat.{0} ℤ use
\[
 V_4=\mathbb Z/4\mathbb Z,\qquad V_8=\mathbb Z/8\mathbb Z.
\]
Both use the native integer-module structure.

Source: native ModuleCat.of and ZMod. -/
def residueFour : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 4)

/-- **The actual order-eight source module retains its original integer action.**

In ModuleCat.{0} ℤ the source of reduction is
\[
 V_8=\mathbb Z/8\mathbb Z.
\]
No projectivity or chosen resolution data are supplied.

Source: native ModuleCat.of and ZMod 8. -/
def residueEight : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 8)

/-- **The original residue quotient is the actual native reduction map.**

For the two original integral modules define
\[
 q:V_8\to V_4,\qquad q([z]_8)=[z]_4.
\]
The native ring homomorphism is reinterpreted as its actual ℤ-linear map.

Source: ZMod.castHom and AddMonoidHom.toIntLinearMap. -/
def residueQuotient : residueEight ⟶ residueFour :=
  ModuleCat.ofHom (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)).toAddMonoidHom.toIntLinearMap

/-- **The actual original residue reduction is epic.**

For q : V₈ ⟶ V₄,
\[
 \mathrm{Epi}(q).
\]
The native reduction is surjective on the actual residue modules.

Source: native ModuleCat.epi_iff_surjective and ZMod.castHom_surjective. -/
instance residueQuotient_epi : Epi residueQuotient :=
  (ModuleCat.epi_iff_surjective residueQuotient).mpr
    (ZMod.castHom_surjective (by decide : 4 ∣ 8))

/-- **The coefficient is the actual ordinary additive Hom functor from the order-four module.**

For the original V₄ define
\[
 F=\operatorname{Hom}_{\mathbb Z}(V_4,-):\mathrm{ModuleCat}_{\mathbb Z}
 \longrightarrow\mathrm{AddCommGrpCat}.
\]
The target Hom coefficient retains its native additive group; no additional
linear scalar structure is claimed.

Source: native preadditiveCoyoneda.obj. -/
def homCoefficient : ModuleCat.{0} ℤ ⥤ AddCommGrpCat.{0} :=
  preadditiveCoyoneda.obj (Opposite.op residueFour)

/-- **The identity of the order-four module has no lift through the original order-eight quotient.**

For the actual q : V₈ ⟶ V₄,
\[
 \nexists g:V_4\to V_8,\quad g\,q=1_{V_4}.
\]
Integer linearity forces 4g(1)=0, whose reduction cannot equal 1 in ZMod 4.

Source: native linear-map scalar preservation and the finite residue obstruction. -/
lemma residue_identity_no_lift : ¬ ∃ g : residueFour ⟶ residueEight, g ≫ residueQuotient = 𝟙 _ := by
  rintro ⟨g, hg⟩
  have hsrc : (4 : ℤ) • (1 : ZMod 4) = 0 := by decide
  have hm := g.hom.map_smul (4 : ℤ) (1 : ZMod 4)
  rw [hsrc, map_zero] at hm
  have hz : (4 : ℤ) • g.hom (1 : ZMod 4) = 0 := hm.symm
  have hq : residueQuotient.hom (g.hom (1 : ZMod 4)) = (1 : ZMod 4) := by
    simpa using congrArg (fun f : residueFour ⟶ residueFour => f.hom (1 : ZMod 4)) hg
  have hfinite : ∀ z : ZMod 8, (4 : ℤ) • z = 0 →
      (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)) z ≠ (1 : ZMod 4) := by decide
  exact hfinite (g.hom (1 : ZMod 4)) hz hq

/-- **The actual Hom image of the epic residue quotient is not epic.**

For the original q and ordinary F=Hom(V₄,−),
\[
 \neg\mathrm{Epi}(F(q)).
\]
The actual identity element of Hom(V₄,V₄) is absent from its image.

Source: native AddCommGrpCat.epi_iff_surjective and residue_identity_no_lift. -/
lemma hom_residueQuotient_not_epi : ¬ Epi (homCoefficient.map residueQuotient) := by
  intro h
  have hs := (AddCommGrpCat.epi_iff_surjective (homCoefficient.map residueQuotient)).mp h
  obtain ⟨g, hg⟩ := hs (𝟙 residueFour)
  apply residue_identity_no_lift
  exact ⟨g, hg⟩

/-- **The original epic residue quotient gives the actual outgoing-zero native short complex.**

For the two original integral residue modules, define
\[
 S:\quad V_8\xrightarrow{q}V_4\xrightarrow{0}V_4.
\]
The native zero-composite field follows from q≫0=0.

Source: native ShortComplex.mk and residueQuotient. -/
def outgoingResidueComplex : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk residueQuotient (0 : residueFour ⟶ residueFour) (by simp)

/-- **The actual original outgoing-zero residue short complex is exact.**

For S with epic q and zero outgoing arrow,
\[
 S.\mathrm{Exact}.
\]
No preservation property of its Hom coefficient is assumed.

Source: native exact_iff_epi and residueQuotient_epi. -/
lemma outgoingResidueComplex_exact : outgoingResidueComplex.Exact :=
  (outgoingResidueComplex.exact_iff_epi rfl).mpr inferInstance

/-- **The actual ordinary Hom coefficient makes the outgoing residue short complex nonexact.**

For the same original S and ordinary F=Hom(V₄,−),
\[
 \neg(S.\mathrm{map}\,F).\mathrm{Exact}.
\]
The failed actual epic map is F(q), not a supplied defect or image-projectivity conclusion.

Source: native exact_iff_epi and hom_residueQuotient_not_epi. -/
lemma hom_outgoingResidueComplex_not_exact :
    ¬ (outgoingResidueComplex.map homCoefficient).Exact := by
  intro h
  have hg : (outgoingResidueComplex.map homCoefficient).g = 0 := by
    change homCoefficient.map (0 : residueFour ⟶ residueFour) = 0
    exact homCoefficient.map_zero _ _
  exact hom_residueQuotient_not_epi
    (((outgoingResidueComplex.map homCoefficient).exact_iff_epi hg).mp h)

/-- **The actual outgoing Hom coefficient defect is nonzero.**

For original S and F=Hom(V₄,−),
\[
 \neg\mathrm{IsZero}(D_R(S,F)).
\]
The actual native defect homology model detects the original failed lift of the identity.

Source: map_exact_iff_outgoingCoefficientDefect_isZero and actual Hom nonexactness. -/
lemma outgoing_hom_defect_not_isZero :
    ¬ IsZero (ShortComplex.outgoingCoefficientDefect outgoingResidueComplex homCoefficient) := by
  intro h
  exact hom_outgoingResidueComplex_not_exact
    ((ShortComplex.map_exact_iff_outgoingCoefficientDefect_isZero outgoingResidueComplex
      homCoefficient outgoingResidueComplex_exact rfl).mpr h)

end CategoryTheory.HomResidueOutgoingCoefficientDefect

