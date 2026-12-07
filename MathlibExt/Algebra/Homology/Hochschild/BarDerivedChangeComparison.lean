/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.EnvelopingTensorChange
public import MathlibExt.Algebra.Homology.Hochschild.DerivedCoefficientNaturality

/-!
# The tensor bar map computes derived coefficient base change

Apply the existing enveloping algebra map to the bar resolution and then the
balanced coefficient transformation. The resulting chain map agrees with the
actual Hochschild algebra/coefficient map under the existing tensor-bar
coordinates. Its components also factor through the actual induction mate.

For ground-projective algebras, native left-derived comparisons identify its
homology map with derived coefficient base change. The coefficient modules may
be nonflat. The two coefficient carriers are lifted to a common height; the bar
algebra map used here is the existing common-algebra-world provider.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped TensorProduct

universe u v w w'

namespace ModuleCat.Algebra.Hochschild.AdjacentBar

variable (k : Type u) [CommRing k]
  {A B : Type v} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M] [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module B N] [Module Bᵐᵒᵖ N]
  [SMulCommClass B Bᵐᵒᵖ N] [SMulCommClass k B N] [SMulCommClass k Bᵐᵒᵖ N]
  [IsScalarTower k B N] [IsScalarTower k Bᵐᵒᵖ N]
  (g : A →ₐ[k] B) (f : M →ₗ[k] N)
  (hl : ∀ a m, f (a • m) = g a • f m)
  (hr : ∀ a m, f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m)

local notation "MH" => ULift.{max u v w w'} M
local notation "NH" => ULift.{max u v w w'} N
local notation "fH" =>
  (show MH →ₗ[k] NH from ModuleCat.Algebra.Hochschild.liftLinearMap f)
local notation "hlH" =>
  (fun (a : A) (m : MH) => congrArg ULift.up (hl a m.down))
local notation "hrH" =>
  (fun (a : A) (m : MH) => congrArg ULift.up (hr a m.down))

/-- The bar tensor chain map applies the existing bar algebra map first and the
existing scalar-changing balanced coefficient map second. -/
def coefficientTensorBarChange :
    coefficientTensorComplex k A MH ⟶ coefficientTensorComplex k B NH :=
  ((coefficientTensorFunctor k A MH).mapHomologicalComplex (.down ℕ)).map
      (envelopingBarAlgebraMap k g) ≫
    envelopingTensorChangeChainAt.{u, v, v, w, w', 0} k g f hl hr (envelopingBar k B)

/-- On a balanced bar tensor, algebra base change maps the whole bar word and
coefficient base change maps the lifted coefficient. -/
theorem coefficientTensorBarChange_mk (n : ℕ) (m : M)
    (x : envelopingBarDegree k A n) :
    letI := EnvelopingCoefficient.rightEnvelopingModule k A MH
    letI := EnvelopingCoefficient.rightEnvelopingModule k B NH
    letI : Module k (envelopingBarDegree k A n).carrier :=
      Module.compHom _ (algebraMap k (EnvelopingAlgebra k A))
    letI : Module k (envelopingBarDegree k B n).carrier :=
      Module.compHom _ (algebraMap k (EnvelopingAlgebra k B))
    ((coefficientTensorBarChange k g f hl hr).f n).hom
        (TensorProduct.Balanced.mk k (EnvelopingAlgebra k A) MH
          (envelopingBarDegree k A n).carrier (ULift.up m) x) =
      TensorProduct.Balanced.mk k (EnvelopingAlgebra k B) NH
        (envelopingBarDegree k B n).carrier (ULift.up (f m))
        (barAlgebraLevelMap k g n x) := by
  letI := EnvelopingCoefficient.rightEnvelopingModule k A MH
  letI := EnvelopingCoefficient.rightEnvelopingModule k B NH
  letI : Module k (envelopingBarDegree k A n).carrier :=
    Module.compHom _ (algebraMap k (EnvelopingAlgebra k A))
  letI : Module k (envelopingBarDegree k B n).carrier :=
    Module.compHom _ (algebraMap k (EnvelopingAlgebra k B))
  let Y := envelopingBarDegree k B n
  let a := (envelopingBarAlgebraMap k g).f n
  have h₁ := ModuleCat.BalancedTensor.map_mk k (EnvelopingAlgebra k A) MH a
    (ULift.up m) x
  have h₂ := envelopingTensorChangeAt_mk.{u, v, v, w, w', 0} k g f hl hr
    Y m (a.hom x)
  change ((envelopingTensorChangeAt.{u, v, v, w, w', 0} k g f hl hr).app Y).hom
      (((coefficientTensorFunctor k A MH).map a).hom
        (TensorProduct.Balanced.mk k (EnvelopingAlgebra k A) MH
          (envelopingBarDegree k A n).carrier (ULift.up m) x)) = _
  exact (congrArg
    ((envelopingTensorChangeAt.{u, v, v, w, w', 0} k g f hl hr).app Y).hom h₁).trans h₂

/-- Inserting the two unit outer factors, tensor bar base change retains them
and applies `g` to the middle word. -/
theorem coefficientTensorBarChange_unit_word (n : ℕ) (m : M) (a : Fin n → A) :
    letI := EnvelopingCoefficient.rightEnvelopingModule k A MH
    letI := EnvelopingCoefficient.rightEnvelopingModule k B NH
    letI : Module k (envelopingBarDegree k A n).carrier :=
      Module.compHom _ (algebraMap k (EnvelopingAlgebra k A))
    letI : Module k (envelopingBarDegree k B n).carrier :=
      Module.compHom _ (algebraMap k (EnvelopingAlgebra k B))
    ((coefficientTensorBarChange k g f hl hr).f n).hom
        (TensorProduct.Balanced.mk k (EnvelopingAlgebra k A) MH
          (envelopingBarDegree k A n).carrier (ULift.up m)
          ((1 : A) ⊗ₜ[k] PiTensorProduct.tprod k (Fin.snoc a 1))) =
      TensorProduct.Balanced.mk k (EnvelopingAlgebra k B) NH
        (envelopingBarDegree k B n).carrier (ULift.up (f m))
        ((1 : B) ⊗ₜ[k] PiTensorProduct.tprod k (Fin.snoc (fun i => g (a i)) 1)) := by
  rw [coefficientTensorBarChange_mk, barAlgebraLevelMap_unit_word]

/-- The tensor-bar coordinates carry the balanced bar change to the existing
Hochschild chain map, with its original signs and coefficient-first convention. -/
theorem coefficientTensorBarChange_hochschild :
    (coefficientTensorChainIso k A MH).inv ≫
        coefficientTensorBarChange k g f hl hr ≫ (coefficientTensorChainIso k B NH).hom =
      ModuleCat.Algebra.Hochschild.mapInSameUniverse
        g.toNonUnitalAlgHom fH hlH hrH := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  rw [ModuleCat.Algebra.Hochschild.mapInSameUniverse_f]
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  cases m with
  | up m =>
      change coefficientTensorLevelEquiv k B NH n
          (((coefficientTensorBarChange k g f hl hr).f n).hom
            ((coefficientTensorLevelEquiv k A MH n).symm
              (ULift.up m ⊗ₜ[k] PiTensorProduct.tprod k a))) =
        ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom fH n
          (ULift.up m ⊗ₜ[k] PiTensorProduct.tprod k a)
      letI := EnvelopingCoefficient.rightEnvelopingModule k A MH
      letI := EnvelopingCoefficient.rightEnvelopingModule k B NH
      letI : Module k (envelopingBarDegree k A n).carrier :=
        Module.compHom _ (algebraMap k (EnvelopingAlgebra k A))
      letI : Module k (envelopingBarDegree k B n).carrier :=
        Module.compHom _ (algebraMap k (EnvelopingAlgebra k B))
      rw [coefficientTensorLevelEquiv_symm_tprod, coefficientTensorBarChange_unit_word,
        coefficientTensorLevelEquiv_mk_tprod,
        ModuleCat.Algebra.Hochschild.linearMap_tprod]
      simpa only [Fin.snoc_last, Fin.init_snoc, MulOpposite.op_one, one_smul]

/-- The inverse coordinate square is the actual balanced bar map. -/
theorem coefficientTensorBarChange_hochschild_inverse :
    (coefficientTensorChainIso k A MH).hom ≫
        ModuleCat.Algebra.Hochschild.mapInSameUniverse
          g.toNonUnitalAlgHom fH hlH hrH ≫ (coefficientTensorChainIso k B NH).inv =
      coefficientTensorBarChange k g f hl hr := by
  rw [← coefficientTensorBarChange_hochschild k g f hl hr]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Each tensor bar component factors through the actual induction mate of the
existing enveloping bar component. -/
theorem coefficientTensorBarChange_induction_mate (n : ℕ) :
    (coefficientTensorFunctor k A MH).map ((envelopingBarAlgebraMap k g).f n) ≫
        (envelopingTensorChangeAt.{u, v, v, w, w', 0} k g f hl hr).app
          (envelopingBarDegree k B n) =
      inducedEnvelopingTensorChangeAt.{u, v, v, w, w', 0} k g f hl hr
          (envelopingBarDegree k A n) ≫
        (coefficientTensorFunctor k B NH).map
          (((ModuleCat.induceRestrictScalarsAdj.{max u v, max u v, 0}
              (envelopingAlgebraMap k g).toRingHom).homEquiv
            (envelopingBarDegree k A n) (envelopingBarDegree k B n)).symm
            ((envelopingBarAlgebraMap k g).f n)) :=
  envelopingTensorChangeAt_mate_factor.{u, v, v, w, w', 0} k g f hl hr _ _ _

variable [Module.Projective k A] [Module.Projective k B]

/-- The homology map of the actual balanced bar change, computed through the
native projective-resolution comparisons, is a derived enveloping base-change map. -/
def tensorBarDerivedBaseChange (n : ℕ) :
    derivedCoefficientObject k A MH n ⟶ derivedCoefficientObject k B NH n :=
  ((envelopingBarProjectiveResolution k A).isoLeftDerivedObj
      (coefficientTensorFunctor k A MH) n).hom ≫
    HomologicalComplex.homologyMap (coefficientTensorBarChange k g f hl hr) n ≫
      ((envelopingBarProjectiveResolution k B).isoLeftDerivedObj
        (coefficientTensorFunctor k B NH) n).inv

/-- The native bar-resolution computation equals the derived coefficient map
transported through the earned Hochschild comparisons. -/
theorem tensorBarDerivedBaseChange_eq (n : ℕ) :
    (tensorBarDerivedBaseChange k g f hl hr n).hom =
      derivedCoefficientBaseChange k A MH g fH hlH hrH n := by
  let jA := coefficientTensorChainIso k A MH
  let jB := coefficientTensorChainIso k B NH
  let aA := (envelopingBarProjectiveResolution k A).isoLeftDerivedObj
    (coefficientTensorFunctor k A MH) n
  let aB := (envelopingBarProjectiveResolution k B).isoLeftDerivedObj
    (coefficientTensorFunctor k B NH) n
  let raw := ModuleCat.Algebra.Hochschild.mapInSameUniverse
    g.toNonUnitalAlgHom fH hlH hrH
  have hMiddle : HomologicalComplex.homologyMap jA.hom n ≫
        HomologicalComplex.homologyMap raw n ≫ HomologicalComplex.homologyMap jB.inv n =
      HomologicalComplex.homologyMap (coefficientTensorBarChange k g f hl hr) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun a => HomologicalComplex.homologyMap a n)
      (coefficientTensorBarChange_hochschild_inverse k g f hl hr)
  rw [derivedCoefficientBaseChange,
    ModuleCat.Algebra.Hochschild.rawHomologyLinearMap_eq_native]
  ext x
  change aB.inv.hom
      ((HomologicalComplex.homologyMap (coefficientTensorBarChange k g f hl hr) n).hom
        (aA.hom.hom x)) =
    aB.inv.hom ((HomologicalComplex.homologyMap jB.inv n).hom
      ((HomologicalComplex.homologyMap raw n).hom
        ((HomologicalComplex.homologyMap jA.hom n).hom (aA.hom.hom x))))
  exact congrArg aB.inv.hom (ConcreteCategory.congr_hom hMiddle (aA.hom.hom x)).symm

end ModuleCat.Algebra.Hochschild.AdjacentBar
