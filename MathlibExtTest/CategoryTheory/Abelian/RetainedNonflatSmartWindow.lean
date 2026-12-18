/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.RetainedWindowComposition
public import MathlibExt.Algebra.Homology.HomologicalComplex.RetainedWindowNaturality
public import MathlibExt.Algebra.Homology.HomologicalComplex.RetainedWindowInterchange
public import MathlibExt.Algebra.Homology.HomologicalComplex.SingleSupportHomologyPreservation
public import MathlibExtTest.CategoryTheory.Abelian.NonflatSmartInterchangeCoefficientCube
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# A nonflat coefficient functor with valid retained-window homology squares

Work in the native category of integer modules. Reuse U = ℤ,
T = (ZMod 4)², F₄(M) = M ⊗[ℤ] T, and the original integral single complex
K₀ = U[0]. Its window is [-1,0], and the retained homology degree is 0.
Strict support makes the relevant local cut and homology diagrams valid.

The functor F₄ still fails to preserve finite limits: its original image of
the injective multiplication-by-four map is not monic. The coefficient
projection p(x,y) = (x,0) is nonzero and noninvertible on the unit probe.
The new equations show that it remains nonzero and noninvertible on actual
mapped-window homology. Integer scalar three supplies an independent invertible
control on that same homology.

Source: the original native tensor/unit controls, single-complex homology,
and the retained-window characteristic and coefficient equations.
-/

public section

namespace CategoryTheory.RetainedNonflatSmartWindow

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CochainComplex HomologicalComplex ComplexShape
open NonsplitIntegralHomTensorBoundary

local notation "K₀" => NonsplitSmartIntervalComparisons.integralSingle
local notation "F₄" => NonsplitCorrectSideTruncationComparisons.tensorCoefficient
local notation "A₀" => (K₀.truncGE (-1)).truncLE 0
local notation "B₀" => (K₀.truncLE 0).truncGE (-1)
local notation "τp" => NonflatSmartInterchangeCoefficientCube.tensorProjectionCoefficient

local instance : K₀.IsStrictlyGE 0 := by
  change ((singleFunctor (ModuleCat.{0} ℤ) 0).obj U).IsStrictlyGE 0
  infer_instance

/-- **Single support also lies above the lower cut.**

For L : CochainComplex (ModuleCat.{0} ℤ) ℤ strictly supported above 0,
\[
 L.\mathrm{IsStrictlyGE}(-1).
\]

Source: the native monotonicity of strict lower support. -/
local instance lowerSingleSupport (L : CochainComplex (ModuleCat.{0} ℤ) ℤ)
    [L.IsStrictlyGE 0] : L.IsStrictlyGE (-1) :=
  L.isStrictlyGE_of_ge (-1) 0 (by omega)

/-- **The lower cut preserves the original single support.**

For L : CochainComplex (ModuleCat.{0} ℤ) ℤ strictly supported above 0,
the actual projection at -1 is an iso, and
\[
 (L.\mathrm{truncGE}(-1)).\mathrm{IsStrictlyGE}(0).
\]

Source: native strict-support transport through the original cut projection. -/
local instance lowerCutSingleSupport (L : CochainComplex (ModuleCat.{0} ℤ) ℤ)
    [L.IsStrictlyGE 0] : (L.truncGE (-1)).IsStrictlyGE 0 := by
  letI : L.IsStrictlyGE (-1) := inferInstance
  exact isStrictlyGE_of_iso (asIso (L.πTruncGE (-1))) 0

/-- **The single-supported native homology data earn the tensor kernel diagram.**

For L : CochainComplex (ModuleCat.{0} ℤ) ℤ strictly supported above and below 0,
and F₄ = (-) ⊗[ℤ] (ZMod 4)², the native preserved left data give
\[
 \mathrm{PreservesLimit}(\mathrm{parallelPair}((L.sc\,0).g,0),F_4).
\]

Source: the kernel field of native preserved left homology data. -/
local instance tensorKernelAtZero (L : CochainComplex (ModuleCat.{0} ℤ) ℤ)
    [L.IsStrictlyGE 0] [L.IsStrictlyLE 0] :
    PreservesLimit (parallelPair (L.sc 0).g 0) F₄ :=
  (inferInstance : (L.sc 0).leftHomologyData.IsPreservedBy F₄).g

/-- **The actual zero incoming arrow earns the tensor cokernel diagram.**

For L : CochainComplex (ModuleCat.{0} ℤ) ℤ strictly supported above -1,
and F₄ = (-) ⊗[ℤ] (ZMod 4)², the incoming cut arrow is zero, so
\[
 \mathrm{PreservesColimit}(\mathrm{parallelPair}((L.sc\,(-1)).f,0),F_4).
\]

Source: native preservation of a zero-arrow cokernel. -/
local instance tensorCokernelAtNegOne (L : CochainComplex (ModuleCat.{0} ℤ) ℤ)
    [L.IsStrictlyGE (-1)] :
    PreservesColimit (parallelPair (L.sc (-1)).f 0) F₄ := by
  rw [smartInterval_incoming_eq_zero L (-1)]
  infer_instance

private noncomputable def nativePathIso :
    ((F₄.mapHomologicalComplex (.up ℤ)).obj A₀).homology 0 ≅
      F₄.obj (K₀.homology 0) :=
  (homologyFunctor (ModuleCat.{0} ℤ) (.up ℤ) 0).mapIso
      (smartIntervalCoefficientIso K₀ F₄ (-1) 0) ≪≫
    smartIntervalNativeHomologyIso
      ((F₄.mapHomologicalComplex (.up ℤ)).obj K₀) (-1) 0 0 (by omega) (by omega) ≪≫
    (K₀.sc 0).mapHomologyIso F₄

/-- **The tensor functor retains its genuine global failure of left exactness.**

In ModuleCat.{0} ℤ, let U = ℤ, T = (ZMod 4)², and F₄(M) = M ⊗[ℤ] T.
The original multiplication-by-four injection has nonmonic image, and
\[
 \neg\mathrm{PreservesFiniteLimits}(F_4).
\]
The local supported-window comparisons below do not alter this original functor.

Source: the original nonflat tensor multiplication-by-four control. -/
lemma tensor_still_not_preservesFiniteLimits : ¬ PreservesFiniteLimits F₄ :=
  NonsplitCorrectSideTruncationComparisons.tensorCoefficient_not_preservesFiniteLimits

/-- **The nonflat tensor functor satisfies the retained interval characteristic.**

In the native category ModuleCat.{0} ℤ, take F₄ = (-) ⊗[ℤ] (ZMod 4)²,
K₀ = ℤ[0], a = -1, b = n = 0, and A₀ = (K₀.truncGE (-1)).truncLE 0.
Strict support earns the two local cut diagrams and the native homology classes.
For the actual W, retained E, and native c,
\[
 H^0(W)\,E_{F_4K_0}\,c_{K_0}=c_{A_0}\,F_4(E_{K_0}).
\]

Source: the retained interval square with earned single-support instances. -/
lemma nonflat_interval_native_characteristic :
    homologyMap (smartIntervalCoefficientIso K₀ F₄ (-1) 0).hom 0 ≫
        (smartIntervalNativeHomologyIso
          ((F₄.mapHomologicalComplex (.up ℤ)).obj K₀)
          (-1) 0 0 (by omega) (by omega)).hom ≫
        ((K₀.sc 0).mapHomologyIso F₄).hom =
      ((A₀.sc 0).mapHomologyIso F₄).hom ≫
        F₄.map (smartIntervalNativeHomologyIso K₀ (-1) 0 0 (by omega) (by omega)).hom :=
  retainedSmartIntervalCoefficient_homology K₀ F₄ (-1) 0 0 (by omega) (by omega)

/-- **The opposite tensor cut order satisfies the same native characteristic.**

For F₄ = (-) ⊗[ℤ] (ZMod 4)² on ModuleCat.{0} ℤ and K₀ = ℤ[0], use
B₀ = (K₀.truncLE 0).truncGE (-1), with retained degree 0. Its actual
cokernel/kernel diagrams are preserved by single support, and
\[
 H^0(W_B)\,E_{F_4K_0}\,c_{K_0}=c_{B_0}\,F_4(E_{K_0}).
\]
The comparisons are native homology maps of these literal complexes.

Source: the cointerval square with earned single-support instances. -/
lemma nonflat_cointerval_native_characteristic :
    homologyMap (smartDualIntervalCoefficientIso K₀ F₄ (-1) 0).hom 0 ≫
        (smartCoIntervalNativeHomologyIso
          ((F₄.mapHomologicalComplex (.up ℤ)).obj K₀)
          (-1) 0 0 (by omega) (by omega)).hom ≫
        ((K₀.sc 0).mapHomologyIso F₄).hom =
      ((B₀.sc 0).mapHomologyIso F₄).hom ≫
        F₄.map (smartCoIntervalNativeHomologyIso K₀ (-1) 0 0 (by omega) (by omega)).hom :=
  retainedSmartDualIntervalCoefficient_homology K₀ F₄ (-1) 0 0 (by omega) (by omega)

/-- **Two actual tensor stages satisfy the composition characteristic.**

In ModuleCat.{0} ℤ, use the same nonflat F₄ twice on K₀ = ℤ[0].
The literal two-stage map has source F₄(F₄(A₀)) and target A(F₄(F₄(K₀))).
All cut and native homology conditions follow from the actual single support.
Writing T = F₄(W₁) ≫ W₂, the native equation is
\[
 H^0(T) E_{F_4F_4K_0} c_{F_4,F_4K_0} F_4(c_{F_4,K_0})
 =c_{F_4,F_4A_0} F_4(c_{F_4,A_0}) (F_4\mathbin{\circ}F_4)(E_{K_0}).
\]

Source: the genuine two-stage coefficient characteristic. -/
lemma nonflat_twoTensorStages_native_characteristic :
    homologyMap
        ((F₄.mapHomologicalComplex (.up ℤ)).map
            (smartIntervalCoefficientIso K₀ F₄ (-1) 0).hom ≫
          (smartIntervalCoefficientIso
            ((F₄.mapHomologicalComplex (.up ℤ)).obj K₀) F₄ (-1) 0).hom) 0 ≫
        (smartIntervalNativeHomologyIso
          ((F₄.mapHomologicalComplex (.up ℤ)).obj
            ((F₄.mapHomologicalComplex (.up ℤ)).obj K₀))
          (-1) 0 0 (by omega) (by omega)).hom ≫
        ((((F₄.mapHomologicalComplex (.up ℤ)).obj K₀).sc 0).mapHomologyIso F₄).hom ≫
        F₄.map ((K₀.sc 0).mapHomologyIso F₄).hom =
      ((((F₄.mapHomologicalComplex (.up ℤ)).obj A₀).sc 0).mapHomologyIso F₄).hom ≫
        F₄.map ((A₀.sc 0).mapHomologyIso F₄).hom ≫
        (F₄ ⋙ F₄).map
          (smartIntervalNativeHomologyIso K₀ (-1) 0 0 (by omega) (by omega)).hom :=
  retainedSmartIntervalCoefficient_homology_twoStages
    K₀ F₄ F₄ (-1) 0 0 (by omega) (by omega)

/-- **The original tensor projection gives an actual retained-homology square.**

Let F₄ = (-) ⊗[ℤ] T on ModuleCat.{0} ℤ, T = (ZMod 4)², K₀ = ℤ[0],
and τp the original tensor coefficient transformation induced by p(x,y) = (x,0).
For A₀ = K₀|[-1,0], let N be the actual composite H⁰(W) E c_{K₀}.
Single support earns the native left and right homology context, and
\[
 H^0((\tau_p)_{A_0})\,N=N\,(\tau_p)_{H^0K_0}.
\]
No component of τp is assumed invertible.

Source: the retained coefficient naturality square and original tensor projection. -/
lemma nonflat_projection_native_square :
    homologyMap ((τp.mapHomologicalComplex (.up ℤ)).app A₀) 0 ≫
        homologyMap (smartIntervalCoefficientIso K₀ F₄ (-1) 0).hom 0 ≫
        (smartIntervalNativeHomologyIso
          ((F₄.mapHomologicalComplex (.up ℤ)).obj K₀)
          (-1) 0 0 (by omega) (by omega)).hom ≫
        ((K₀.sc 0).mapHomologyIso F₄).hom =
      homologyMap (smartIntervalCoefficientIso K₀ F₄ (-1) 0).hom 0 ≫
        (smartIntervalNativeHomologyIso
          ((F₄.mapHomologicalComplex (.up ℤ)).obj K₀)
          (-1) 0 0 (by omega) (by omega)).hom ≫
        ((K₀.sc 0).mapHomologyIso F₄).hom ≫ τp.app (K₀.homology 0) :=
  retainedSmartInterval_homology_coefficient K₀ τp (-1) 0 0 (by omega) (by omega)

/-- **The original projection is nonzero on the original single homology.**

For K₀ = ℤ[0], F₄ = (-) ⊗[ℤ] (ZMod 4)², and the original τp induced by
p(x,y) = (x,0), native single homology identifies H⁰ K₀ with U = ℤ. Thus
\[
 (\tau_p)_{H^0K_0}\ne0.
\]
The proof transports the original nonzero unit component through that native iso.

Source: native single homology and the original tensor-unit projection readout. -/
lemma projection_on_original_homology_ne_zero : τp.app (K₀.homology 0) ≠ 0 := by
  let e : K₀.homology 0 ≅ U := singleObjHomologySelfIso (.up ℤ) 0 U
  intro hz
  apply NonflatSmartInterchangeCoefficientCube.tensorProjectionCoefficient_unit_ne_zero
  apply (cancel_epi (F₄.map e.hom)).1
  simpa only [hz, CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero] using
    τp.naturality e.hom

/-- **The original projection remains noninvertible on single homology.**

In ModuleCat.{0} ℤ, with K₀ = ℤ[0], F₄ = (-) ⊗[ℤ] (ZMod 4)², and
the original coefficient projection τp, the native H⁰ K₀ ≅ ℤ comparison gives
\[
 \neg\mathrm{IsIso}((\tau_p)_{H^0K_0}).
\]
It transports the actual noninvertible unit component, without adding projectivity
or fullness hypotheses.

Source: native single homology and the original noninvertible unit projection. -/
lemma projection_on_original_homology_not_isIso :
    ¬ IsIso (τp.app (K₀.homology 0)) := by
  let e : K₀.homology 0 ≅ U := singleObjHomologySelfIso (.up ℤ) 0 U
  let eF := F₄.mapIso e
  have h : τp.app U = eF.inv ≫ τp.app (K₀.homology 0) ≫ eF.hom := by
    apply (cancel_epi eF.hom).1
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using τp.naturality e.hom
  intro hi
  letI := hi
  apply NonflatSmartInterchangeCoefficientCube.tensorProjectionCoefficient_unit_not_isIso
  rw [h]
  infer_instance

/-- **The mapped-window homology projection is nonzero.**

For F₄ = (-) ⊗[ℤ] (ZMod 4)² and A₀ = ℤ[0]|[-1,0] in ModuleCat.{0} ℤ,
let τp be the original noninvertible coefficient projection. The actual native
retained-window normalization is an iso, and its coefficient square implies
\[
 H^0((\tau_p)_{A_0})\ne0.
\]
The nonzero map acts on H⁰(F₄ A₀).

Source: the native retained coefficient square and the nonzero original-homology component. -/
lemma window_projection_homology_ne_zero :
    homologyMap ((τp.mapHomologicalComplex (.up ℤ)).app A₀) 0 ≠ 0 := by
  have h :
      homologyMap ((τp.mapHomologicalComplex (.up ℤ)).app A₀) 0 ≫ nativePathIso.hom =
        nativePathIso.hom ≫ τp.app (K₀.homology 0) := nonflat_projection_native_square
  intro hz
  apply projection_on_original_homology_ne_zero
  apply (cancel_epi nativePathIso.hom).1
  simpa only [hz, CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero] using h.symm

/-- **The mapped-window homology projection is noninvertible.**

In ModuleCat.{0} ℤ, take A₀ = ℤ[0]|[-1,0], F₄ = (-) ⊗[ℤ] (ZMod 4)²,
and the original coefficient projection τp. The actual retained-window square
conjugates its homology map to the original-homology component, so
\[
 \neg\mathrm{IsIso}(H^0((\tau_p)_{A_0})).
\]
All conjugating maps are the native and actual cut comparisons already constructed.

Source: the retained coefficient square and the noninvertible original-homology component. -/
lemma window_projection_homology_not_isIso :
    ¬ IsIso (homologyMap ((τp.mapHomologicalComplex (.up ℤ)).app A₀) 0) := by
  have hs :
      homologyMap ((τp.mapHomologicalComplex (.up ℤ)).app A₀) 0 ≫ nativePathIso.hom =
        nativePathIso.hom ≫ τp.app (K₀.homology 0) := nonflat_projection_native_square
  have h : τp.app (K₀.homology 0) =
      nativePathIso.inv ≫
        homologyMap ((τp.mapHomologicalComplex (.up ℤ)).app A₀) 0 ≫ nativePathIso.hom := by
    apply (cancel_epi nativePathIso.hom).1
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hs.symm
  intro hi
  letI := hi
  apply projection_on_original_homology_not_isIso
  rw [h]
  infer_instance

/-- **Integer coefficient scalars satisfy the same native retained square.**

For F₄ = (-) ⊗[ℤ] (ZMod 4)², K₀ = ℤ[0], A₀ = K₀|[-1,0], and any
k : ℤ, use the actual coefficient endomorphism k • 𝟙 F₄. If N is the native
retained-window normalization, then
\[
 H^0((k\,1_{F_4})_{A_0})N=N\,(k\,1_{F_4(H^0K_0)}).
\]
The scalar is the canonical integer action on preadditive hom groups.

Source: native coefficient naturality and NatTrans.app_zsmul. -/
lemma integer_scalar_native_square (k : ℤ) :
    homologyMap ((((k • (𝟙 F₄)).mapHomologicalComplex (.up ℤ)).app A₀)) 0 ≫
        homologyMap (smartIntervalCoefficientIso K₀ F₄ (-1) 0).hom 0 ≫
        (smartIntervalNativeHomologyIso
          ((F₄.mapHomologicalComplex (.up ℤ)).obj K₀)
          (-1) 0 0 (by omega) (by omega)).hom ≫
        ((K₀.sc 0).mapHomologyIso F₄).hom =
      homologyMap (smartIntervalCoefficientIso K₀ F₄ (-1) 0).hom 0 ≫
        (smartIntervalNativeHomologyIso
          ((F₄.mapHomologicalComplex (.up ℤ)).obj K₀)
          (-1) 0 0 (by omega) (by omega)).hom ≫
        ((K₀.sc 0).mapHomologyIso F₄).hom ≫
        k • (𝟙 (F₄.obj (K₀.homology 0))) := by
  simpa using
    (retainedSmartInterval_homology_coefficient
      K₀ (k • (𝟙 F₄)) (-1) 0 0 (by omega) (by omega))

private lemma four_tensor_element (M : ModuleCat.{0} ℤ) (x : F₄.obj M) :
    (4 : ℤ) • x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [← TensorProduct.tmul_smul, four_coefficient, TensorProduct.tmul_zero]
  | add x y hx hy => simp only [smul_add, hx, hy, add_zero]

private lemma four_tensor_morphism {M N : ModuleCat.{0} ℤ}
    (f : F₄.obj M ⟶ F₄.obj N) : (4 : ℤ) • f = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simpa using four_tensor_element N (f.hom x)

private lemma nine_tensor_identity :
    (9 : ℤ) • (𝟙 (F₄.obj (K₀.homology 0))) = 𝟙 _ := by
  have h4 := four_tensor_morphism (𝟙 (F₄.obj (K₀.homology 0)))
  calc
    (9 : ℤ) • (𝟙 (F₄.obj (K₀.homology 0))) =
        ((2 : ℤ) * 4 + 1) • (𝟙 (F₄.obj (K₀.homology 0))) := by norm_num
    _ = (2 : ℤ) • ((4 : ℤ) • (𝟙 (F₄.obj (K₀.homology 0)))) + 𝟙 _ := by
      rw [add_smul, smul_smul, one_smul]
    _ = _ := by rw [h4, smul_zero, zero_add]

/-- **Scalar three is an involution on actual mapped-window homology.**

In ModuleCat.{0} ℤ, use F₄ = (-) ⊗[ℤ] (ZMod 4)² and A₀ = ℤ[0]|[-1,0].
The native retained coefficient square normalizes the actual scalar-three map σ.
Four annihilates every tensor coefficient morphism, so nine acts as one and
\[
 \sigma\gg\sigma=1_{H^0(F_4A_0)}.
\]
This positive scalar control uses the same homology as the noninvertible projection.

Source: the integer coefficient square and the original four-torsion tensor coefficient. -/
lemma window_scalar_three_involution :
    homologyMap ((((3 : ℤ) • (𝟙 F₄)).mapHomologicalComplex (.up ℤ)).app A₀) 0 ≫
      homologyMap ((((3 : ℤ) • (𝟙 F₄)).mapHomologicalComplex (.up ℤ)).app A₀) 0 =
        𝟙 _ := by
  let σ := homologyMap
    ((((3 : ℤ) • (𝟙 F₄)).mapHomologicalComplex (.up ℤ)).app A₀) 0
  let m := (3 : ℤ) • (𝟙 (F₄.obj (K₀.homology 0)))
  have hm : m ≫ m = 𝟙 _ := by
    dsimp [m]
    calc
      ((3 : ℤ) • (𝟙 (F₄.obj (K₀.homology 0)))) ≫ ((3 : ℤ) • (𝟙 _)) =
          (9 : ℤ) • (𝟙 _) := by
        rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.id_comp, smul_smul]
        norm_num
      _ = _ := nine_tensor_identity
  have hs : σ ≫ nativePathIso.hom = nativePathIso.hom ≫ m := integer_scalar_native_square 3
  change σ ≫ σ = 𝟙 _
  apply (cancel_mono nativePathIso.hom).1
  calc
    (σ ≫ σ) ≫ nativePathIso.hom = σ ≫ (σ ≫ nativePathIso.hom) :=
      Category.assoc _ _ _
    _ = σ ≫ (nativePathIso.hom ≫ m) := congrArg (fun t => σ ≫ t) hs
    _ = (σ ≫ nativePathIso.hom) ≫ m := (Category.assoc _ _ _).symm
    _ = (nativePathIso.hom ≫ m) ≫ m := congrArg (fun t => t ≫ m) hs
    _ = nativePathIso.hom := by rw [Category.assoc, hm, Category.comp_id]
    _ = _ := (Category.id_comp _).symm

/-- **The actual scalar-three homology map is invertible.**

For F₄ = (-) ⊗[ℤ] (ZMod 4)² on ModuleCat.{0} ℤ and A₀ = ℤ[0]|[-1,0],
the scalar-three coefficient transformation induces an actual native homology map σ.
Its proved involution identity earns
\[
 \mathrm{IsIso}(\sigma).
\]
The inverse is σ itself, rather than an assumed coefficient comparison.

Source: the scalar-three involution on mapped-window homology. -/
lemma window_scalar_three_isIso :
    IsIso (homologyMap
      ((((3 : ℤ) • (𝟙 F₄)).mapHomologicalComplex (.up ℤ)).app A₀) 0) := by
  let σ := homologyMap
    ((((3 : ℤ) • (𝟙 F₄)).mapHomologicalComplex (.up ℤ)).app A₀) 0
  have h : σ ≫ σ = 𝟙 _ := window_scalar_three_involution
  let e : ((F₄.mapHomologicalComplex (.up ℤ)).obj A₀).homology 0 ≅
      ((F₄.mapHomologicalComplex (.up ℤ)).obj A₀).homology 0 :=
    { hom := σ
      inv := σ
      hom_inv_id := h
      inv_hom_id := h }
  change IsIso e.hom
  infer_instance

end CategoryTheory.RetainedNonflatSmartWindow
