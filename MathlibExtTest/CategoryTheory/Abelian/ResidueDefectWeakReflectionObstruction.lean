/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectWeakPreservationTransfer
public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectHomologyRelativeCriteria
public import MathlibExtTest.CategoryTheory.Abelian.NoninvertibleResidueDefectTransfer

/-!
# The left coefficient condition is essential for actual outgoing reflection

Use the original integral quotient q:V₈⟶V₄ and outgoing-zero exact source
S=(V₈→V₄→V₄), with arrows q and zero. Let H₄=Hom(V₄,-),
H₈=Hom(V₈,-) and u:H₄⟶H₈ be the original quotient precomposition.
Every u component is monic, and u_{V₄} is an isomorphism. Nevertheless
u_{V₈} is not epic. The actually mapped S under H₈ is exact: an arbitrary
homomorphism V₈→V₄ lifts through q by multiplication on V₈. The original
H₄ image is nonexact and has a nonzero outgoing defect.

Thus the actual outgoing defect map induced by this noninvertible u is not
monic, although its middle coefficient component is an isomorphism. This
shows why the native four-lemma reflection requires the epic left component.
No projectivity of the integral residue modules or global Hom exactness is assumed.

Source: native cyclic-module generators and the original quotient/Hom defect controls.
-/

public section

namespace CategoryTheory.ResidueDefectWeakReflectionObstruction

open CategoryTheory CategoryTheory.Limits
open HomResidueOutgoingCoefficientDefect NoninvertibleResidueDefectTransfer

/-- **An order-eight multiplier is an actual integral module endomorphism.**

For n:ZMod8 and the original V₈:ModuleCat.{0} ℤ, define
\[
 m_{8,n}:V_8\to V_8,\qquad x\mapsto nx.
\]
Its original integer scalar action is retained.

Source: the native ZMod ring multiplication and integer scalar action. -/
def residueEightMultiply (n : ZMod 8) : residueEight ⟶ residueEight :=
  ModuleCat.ofHom
    { toFun := fun x => n * x
      map_add' := fun x y => mul_add n x y
      map_smul' := fun r x => by
        simp only [zsmul_eq_mul]
        exact mul_left_comm n (r : ZMod 8) x }

/-- **An order-four multiplier is an actual integral module endomorphism.**

For n:ZMod4 and the original V₄:ModuleCat.{0} ℤ, define
\[
 m_{4,n}:V_4\to V_4,\qquad x\mapsto nx.
\]
No linearity over a new coefficient ring is substituted.

Source: the native ZMod ring multiplication and integer scalar action. -/
def residueFourMultiply (n : ZMod 4) : residueFour ⟶ residueFour :=
  ModuleCat.ofHom
    { toFun := fun x => n * x
      map_add' := fun x y => mul_add n x y
      map_smul' := fun r x => by
        simp only [zsmul_eq_mul]
        exact mul_left_comm n (r : ZMod 4) x }

/-- **Every actual order-eight Hom class lifts through the original quotient.**

For H₈=Hom(V₈,-) and q:V₈⟶V₄,
\[
 \operatorname{Epi}(H_8(q)).
\]
A lift of f:V₈⟶V₄ is multiplication on V₈ by a lift of f(1).

Source: the original surjective q, integer generators and native Hom postcomposition. -/
lemma homEight_residueQuotient_epi : Epi (homEightCoefficient.map residueQuotient) := by
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro f
  obtain ⟨n, hn⟩ := (ModuleCat.epi_iff_surjective residueQuotient).mp
    inferInstance (f.hom 1)
  refine ⟨residueEightMultiply n, ?_⟩
  change residueEightMultiply n ≫ residueQuotient = f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective x
  subst x
  have hcast : (z : ZMod 8) = z • (1 : ZMod 8) := by simp only [zsmul_eq_mul, mul_one]
  rw [hcast]
  change residueQuotient.hom ((residueEightMultiply n).hom (z • 1)) = f.hom (z • 1)
  calc
    residueQuotient.hom ((residueEightMultiply n).hom (z • 1)) =
        z • residueQuotient.hom ((residueEightMultiply n).hom 1) := by
      rw [(residueEightMultiply n).hom.map_smul z 1, residueQuotient.hom.map_smul z _]
    _ = z • f.hom 1 := by
      change z • residueQuotient.hom (n * 1) = z • f.hom 1
      rw [mul_one, hn]
    _ = f.hom (z • 1) := (f.hom.map_smul z 1).symm

/-- **The actual middle quotient-precomposition component is epic.**

For the original u:H₄⟶H₈ at V₄,
\[
 \operatorname{Epi}(u_{V_4}).
\]
Every f:V₈⟶V₄ factors through q by multiplication on V₄ by f(1).

Source: native integer cyclic generators and actual quotient precomposition. -/
lemma quotientPrecomposition_four_component_epi :
    Epi (quotientPrecomposition.app residueFour) := by
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro f
  refine ⟨residueFourMultiply (f.hom 1), ?_⟩
  change residueQuotient ≫ residueFourMultiply (f.hom 1) = f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective x
  subst x
  have hcast : (z : ZMod 8) = z • (1 : ZMod 8) := by simp only [zsmul_eq_mul, mul_one]
  rw [hcast]
  change (residueFourMultiply (f.hom 1)).hom (residueQuotient.hom (z • 1)) =
    f.hom (z • 1)
  have hq : residueQuotient.hom 1 = 1 := by simp [residueQuotient]
  calc
    (residueFourMultiply (f.hom 1)).hom (residueQuotient.hom (z • 1)) =
        z • (residueFourMultiply (f.hom 1)).hom (residueQuotient.hom 1) := by
      rw [residueQuotient.hom.map_smul z 1,
        (residueFourMultiply (f.hom 1)).hom.map_smul z _]
    _ = z • f.hom 1 := by
      change z • (f.hom 1 * residueQuotient.hom 1) = z • f.hom 1
      rw [hq, mul_one]
    _ = f.hom (z • 1) := (f.hom.map_smul z 1).symm

/-- **The actual middle component is an isomorphism despite the noninvertible coefficient.**

For the same original u and V₄,
\[
 \operatorname{IsIso}(u_{V_4}).
\]
Its actual monomorphism and epimorphism give the native abelian-category result.

Source: the original component monomorphism and the earned component epimorphism. -/
lemma quotientPrecomposition_four_component_isIso :
    IsIso (quotientPrecomposition.app residueFour) := by
  letI := quotientPrecomposition_component_mono residueFour
  letI := quotientPrecomposition_four_component_epi
  infer_instance

/-- **The order-eight Hom coefficient earns exactness of the original outgoing-zero source.**

For actual S=outgoingResidueComplex and H₈,
\[
 (S\mathrm{map}H_8).\mathrm{Exact}.
\]
The original zero outgoing arrow and the constructed epimorphism H₈(q) suffice.

Source: native exact_iff_epi and homEight_residueQuotient_epi. -/
lemma homEight_outgoingResidueComplex_exact :
    (outgoingResidueComplex.map homEightCoefficient).Exact := by
  apply (ShortComplex.exact_iff_epi _ (by simp [outgoingResidueComplex])).mpr
  exact homEight_residueQuotient_epi

/-- **The actual order-eight Hom outgoing defect is zero.**

For the unchanged actual source S and coefficient H₈,
\[
 D_R(S,H_8)=0.
\]
Its zero-object property is derived from the actually proved mapped exactness.

Source: the outgoing-defect homology exactness equivalence. -/
lemma outgoing_homEight_defect_isZero :
    IsZero (ShortComplex.outgoingCoefficientDefect outgoingResidueComplex homEightCoefficient) :=
  (ShortComplex.map_exact_iff_outgoingCoefficientDefect_isZero outgoingResidueComplex
    homEightCoefficient outgoingResidueComplex_exact rfl).mp homEight_outgoingResidueComplex_exact

/-- **The actual outgoing defect map fails to be monic when the left component is not epic.**

For the original S and noninvertible u:H₄⟶H₈,
\[
 \neg\operatorname{Mono}(D_R(S,u)).
\]
Its source defect is the original nonzero Hom defect and its target defect is zero.

Source: native monic cancellation and the actual two outgoing defect controls. -/
lemma quotientPrecomposition_outgoing_defect_not_mono :
    ¬ Mono (ShortComplex.outgoingCoefficientDefectMap
      outgoingResidueComplex quotientPrecomposition) := by
  intro h
  letI : Mono (ShortComplex.outgoingCoefficientDefectMap
    outgoingResidueComplex quotientPrecomposition) := h
  apply outgoing_hom_defect_not_isZero
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_mono (ShortComplex.outgoingCoefficientDefectMap
    outgoingResidueComplex quotientPrecomposition)).1
  rw [Category.id_comp, CategoryTheory.Limits.zero_comp]
  exact outgoing_homEight_defect_isZero.eq_of_tgt _ _

/-- **The actual relative coefficient kernel is nonzero at the original residue quotient.**

For S=outgoingResidueComplex and original u:H₄⟶H₈, let qᵤ be the native
cokernel.map of the coefficient square on S.f. Then
\[
 \neg\operatorname{IsZero}(\ker q_u).
\]
The middle component is epic, but the actual outgoing defect map is not invertible.

Source: the actual relative-kernel criterion and the non-monic residue defect map. -/
lemma quotientPrecomposition_relative_kernel_not_isZero :
    let q := cokernel.map (homCoefficient.map outgoingResidueComplex.f)
      (homEightCoefficient.map outgoingResidueComplex.f)
      (quotientPrecomposition.app outgoingResidueComplex.X₁)
      (quotientPrecomposition.app outgoingResidueComplex.X₂)
      (quotientPrecomposition.naturality outgoingResidueComplex.f)
    ¬ IsZero (kernel q) := by
  letI := quotientPrecomposition_four_component_epi
  intro hz
  letI : IsIso (ShortComplex.outgoingCoefficientDefectMap
      outgoingResidueComplex quotientPrecomposition) :=
    (ShortComplex.outgoingCoefficientDefectMap_isIso_iff_relative_kernel_isZero
      outgoingResidueComplex quotientPrecomposition outgoingResidueComplex_exact rfl).mpr hz
  exact quotientPrecomposition_outgoing_defect_not_mono inferInstance

/-- **The original coefficient homology map is not an isomorphism.**

For the same actual source and coefficient u,
\[
 \neg\operatorname{IsIso}\bigl(H(S\mathrm{mapNatTrans}u)\bigr).
\]
The actual outgoing chart square transfers the earned noninvertibility of its defect map.

Source: outgoingCoefficientHomologyMap_isIso_iff_defectMap_isIso and the residue defect control. -/
lemma quotientPrecomposition_actual_homologyMap_not_isIso :
    ¬ IsIso (ShortComplex.homologyMap (outgoingResidueComplex.mapNatTrans
      quotientPrecomposition)) := by
  intro hh
  letI : IsIso (ShortComplex.outgoingCoefficientDefectMap
      outgoingResidueComplex quotientPrecomposition) :=
    (ShortComplex.outgoingCoefficientHomologyMap_isIso_iff_defectMap_isIso
      outgoingResidueComplex quotientPrecomposition outgoingResidueComplex_exact rfl).mp hh
  exact quotientPrecomposition_outgoing_defect_not_mono inferInstance

/-- **The epic-left condition is essential even with an isomorphic middle component.**

For the original outgoing-zero exact S and u,
\[
 \operatorname{IsIso}(u_{S.X_2}),\quad
 \neg\operatorname{Epi}(u_{S.X_1}),\quad
 (S\mathrm{map}H_8).\mathrm{Exact},\quad
 \neg(S\mathrm{map}H_4).\mathrm{Exact},\quad
 \neg\operatorname{Mono}(D_R(S,u)).
\]
All coefficient components and source arrows are the original residue maps.

Source: the earned cyclic lifts and original nonliftable Hom defect. -/
lemma genuine_left_condition_obstruction :
    IsIso (quotientPrecomposition.app outgoingResidueComplex.X₂) ∧
      ¬ Epi (quotientPrecomposition.app outgoingResidueComplex.X₁) ∧
      (outgoingResidueComplex.map homEightCoefficient).Exact ∧
      ¬ (outgoingResidueComplex.map homCoefficient).Exact ∧
      ¬ Mono (ShortComplex.outgoingCoefficientDefectMap
        outgoingResidueComplex quotientPrecomposition) :=
  ⟨quotientPrecomposition_four_component_isIso, quotientPrecomposition_eight_component_not_epi,
    homEight_outgoingResidueComplex_exact, hom_outgoingResidueComplex_not_exact,
    quotientPrecomposition_outgoing_defect_not_mono⟩

end CategoryTheory.ResidueDefectWeakReflectionObstruction
