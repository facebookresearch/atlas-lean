/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.LeftDerived.BifunctorColimits
import MathlibExt.CategoryTheory.Abelian.LeftDerived.Linear
import MathlibExt.Algebra.Category.ModuleCat.RegularElementResolution
import MathlibExt.Algebra.Category.ModuleCat.RegularElementExt
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Ring.Opposite
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.Data.ZMod.Basic
meta import Lean.Elab.Tactic.Omega

/-!
# A first-Tor class dying in a filtered coefficient diagram

The regular two-term resolution of the principal integer quotient by `2`
computes first Tor with coefficients `ℤ/6ℤ`. Its class detected by `3` is nonzero.
The coefficient diagram is indexed by `ℕ`, with every transition multiplying
by `2`. The next transition kills this Tor class, although the transition is
nonzero on the coefficient module.

The filtered diagram has no terminal object. Exact filtered module colimits
and tensor colimit preservation on projective terms give the derived
coefficient-colimit comparison. Both the original coefficient-injection route
and the Tor-colimit injection kill the represented class; the canonical
comparison identifies these actual routes.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MulOpposite
open scoped ZeroObject

noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.FilteredTorOne

private abbrev S := ℤᵐᵒᵖ
private abbrev C := ModuleCat.{0} S
private abbrev X : C :=
  letI : Module S (ZMod 6)ᵐᵒᵖ :=
    Module.compHom _ (Int.castRingHom (ZMod 6)).op
  ModuleCat.of S (ZMod 6)ᵐᵒᵖ

local instance : Module S X := X.isModule

private abbrev U : C := ModuleCat.RegularElement.rightRegular.{0, 0} ℤ
private abbrev Y : C := ModuleCat.RegularElement.quotient.{0, 0} ℤ 2

private theorem twoRegular : IsLeftRegular (2 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h

private def P : ProjectiveResolution Y :=
  ModuleCat.RegularElement.projectiveResolution.{0, 0} ℤ 2 twoRegular

private abbrev F : C ⥤ C ⥤ C := curriedTensor C
private abbrev G : C ⥤ C := (F.leftDerivedBifunctor 1).obj Y
private abbrev H : C ⥤ C := F.flip.obj X
private abbrev K : ChainComplex C ℕ :=
  (H.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
private abbrev T : C := G.obj X

private def regularUnitIso : U ≅ 𝟙_ C where
  hom := ModuleCat.ofHom
    { toFun := ULift.down
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  inv := ModuleCat.ofHom
    { toFun := ULift.up
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  hom_inv_id := by ext x; rfl
  inv_hom_id := by ext; rfl

private def unitIso : K.X 1 ≅ X := (H.mapIso regularUnitIso) ≪≫ (λ_ X)
private def oneU : U := ULift.up (1 : S)
private def three : X := op (3 : ZMod 6)
private def tau : K.X 1 := unitIso.inv.hom three

private lemma twoThree : (op (2 : ℤ) : S) • three = 0 := by
  apply MulOpposite.unop_injective
  decide

private lemma three_ne_zero : three ≠ 0 := by
  intro h
  have hz := congrArg (fun x : X => x.unop) h
  exact (by decide : (3 : ZMod 6) ≠ 0) hz

private lemma resolving_d : P.complex.d 1 0 = (op (2 : ℤ) : S) • (𝟙 U) := by
  change ModuleCat.RegularElement.leftMultiplication.{0, 0} ℤ 2 =
    (op (2 : ℤ) : S) • (𝟙 U)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  change x.down * op (2 : ℤ) = op (2 : ℤ) * x.down
  exact mul_comm _ _

private lemma tensor_d : K.d 1 0 = (op (2 : ℤ) : S) • (𝟙 (K.X 1)) := by
  have hd := congrArg (fun f : U ⟶ U => H.map f) resolving_d
  have hs := CategoryTheory.Functor.map_smul H (op (2 : ℤ)) (𝟙 U)
  have hi := CategoryTheory.Functor.map_id H U
  exact hd.trans (hs.trans (congrArg (fun f : H.obj U ⟶ H.obj U =>
    (op (2 : ℤ) : S) • f) hi))

private lemma tau_cycle : (K.d 1 0).hom tau = 0 := by
  let u : X →ₗ[S] K.X 1 := unitIso.inv.hom
  have h : (K.d 1 0).hom tau = (op (2 : ℤ) : S) • u three :=
    congrArg (fun f : K.X 1 ⟶ K.X 0 => f.hom tau) tensor_d
  exact h.trans ((u.map_smul (op (2 : ℤ)) three).symm.trans
    ((congrArg u twoThree).trans u.map_zero))

private def representative : U ⟶ K.X 1 :=
  ModuleCat.RegularElement.regularHomFrom ℤ (K.X 1) tau

private lemma representative_one : representative.hom oneU = tau := by
  change (1 : S) • tau = tau
  exact one_smul S tau

private lemma representative_closed : representative ≫ K.d 1 0 = 0 := by
  apply (ModuleCat.RegularElement.regularHomEquiv ℤ (K.X 0)).injective
  change (K.d 1 0).hom (representative.hom oneU) = 0
  exact (congrArg (K.d 1 0).hom representative_one).trans tau_cycle

private def cycleLift : U ⟶ K.cycles 1 :=
  K.liftCycles representative 0 (ChainComplex.next_nat_succ 0) representative_closed

private lemma higher_d_zero : K.d 2 1 = 0 := by
  have h : IsZero (K.X 2) :=
    H.map_isZero (ModuleCat.RegularElement.projectiveResolution_isZero_above.{0, 0}
      ℤ 2 twoRegular 2 (by decide))
  exact h.eq_of_src _ _

private def cyclesIso : K.cycles 1 ≅ K.homology 1 :=
  K.isoHomologyπ 2 1 (ChainComplex.prev ℕ 1) higher_d_zero

private def comparison : T ≅ K.homology 1 := P.isoLeftDerivedObj H 1
private def classMap : U ⟶ T := cycleLift ≫ cyclesIso.hom ≫ comparison.inv
private def detector : T ⟶ X :=
  comparison.hom ≫ cyclesIso.inv ≫ K.iCycles 1 ≫ unitIso.hom
private def xi : T := classMap.hom oneU

private lemma classMap_detector : classMap ≫ detector = representative ≫ unitIso.hom := by
  dsimp only [classMap, detector]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  simpa only [cycleLift, Category.assoc] using
    congrArg (fun f : U ⟶ K.X 1 => f ≫ unitIso.hom)
      (K.liftCycles_i representative 0 (ChainComplex.next_nat_succ 0) representative_closed)

private lemma detector_xi : detector.hom xi = three := by
  have h := congrArg (fun f : U ⟶ X => f.hom oneU) classMap_detector
  have hu := congrArg (fun f : X ⟶ X => f.hom three) unitIso.inv_hom_id
  exact h.trans ((congrArg unitIso.hom.hom representative_one).trans hu)

private instance detector_mono : Mono detector := by
  dsimp only [detector]
  infer_instance

private lemma detector_injective : Function.Injective detector.hom :=
  (ModuleCat.mono_iff_injective detector).mp inferInstance

private lemma xi_ne_zero : xi ≠ 0 := by
  intro h
  have hx : detector.hom xi = 0 := (congrArg detector.hom h).trans detector.hom.map_zero
  exact three_ne_zero (detector_xi.symm.trans hx)

private lemma G_map_scalar (r : S) : G.map (r • (𝟙 X)) = r • (𝟙 T) := by
  have h : F.flip.map (r • (𝟙 X)) = r • (𝟙 (F.flip.obj X)) := by
    apply NatTrans.ext
    funext A
    change (F.obj A).map (r • (𝟙 X)) = r • (𝟙 ((F.obj A).obj X))
    rw [CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id]
  change (NatTrans.leftDerived (F.flip.map (r • (𝟙 X))) 1).app Y = r • (𝟙 T)
  rw [h, NatTrans.leftDerived_smul, NatTrans.leftDerived_id,
    NatTrans.app_smul, NatTrans.id_app]
  rfl

private lemma scalar_kills_xi : (G.map ((op (2 : ℤ) : S) • (𝟙 X))).hom xi = 0 := by
  apply detector_injective
  rw [G_map_scalar]
  have h : detector.hom (((op (2 : ℤ) : S) • (𝟙 T)).hom xi) =
      (op (2 : ℤ) : S) • three := by
    change detector.hom ((op (2 : ℤ) : S) • xi) = _
    rw [map_smul, detector_xi]
  exact h.trans (twoThree.trans detector.hom.map_zero.symm)

private def coefficients : ℕ ⥤ C where
  obj _ := X
  map {n m} _ := (op (2 : ℤ) : S) ^ (m - n) • (𝟙 X)
  map_id n := by simp
  map_comp {n m k} f g := by
    have hnm : n ≤ m := leOfHom f
    have hmk : m ≤ k := leOfHom g
    have he : (m - n) + (k - m) = k - n := by omega
    change (op (2 : ℤ) : S) ^ (k - n) • (𝟙 X) =
      ((op (2 : ℤ) : S) ^ (m - n) • (𝟙 X)) ≫
        ((op (2 : ℤ) : S) ^ (k - m) • (𝟙 X))
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      smul_smul, ← pow_add, he]

private def step : (0 : ℕ) ⟶ 1 := homOfLE (by omega)

private lemma coefficient_step : coefficients.map step = (op (2 : ℤ) : S) • (𝟙 X) := by
  simp [coefficients]

private def oneX : X := op (1 : ZMod 6)

private lemma coefficient_step_value : (coefficients.map step).hom oneX = op (2 : ZMod 6) := by
  rw [coefficient_step]
  apply MulOpposite.unop_injective
  decide

private lemma tor_step : ((coefficients ⋙ G).map step).hom xi = 0 := by
  change (G.map (coefficients.map step)).hom xi = 0
  rw [coefficient_step]
  exact scalar_kills_xi

private theorem hF : ∀ A : C, Projective A → PreservesColimitsOfShape ℕ (F.obj A) :=
  fun _ _ => by infer_instance

local instance : (colim (J := ℕ) (C := C)).PreservesHomology := by
  let : HasExactColimitsOfShape ℕ C := by infer_instance
  infer_instance

private def coefficientColimitComparison :
    G.obj (colimit coefficients) ≅ colimit (coefficients ⋙ G) :=
  F.leftDerivedBifunctorCoefficientColimitIso (hF := hF) ℕ Y 1 coefficients

private lemma derived_injection_zero :
    (G.map (colimit.ι coefficients 0)).hom xi = 0 := by
  have h := congrArg (fun f : X ⟶ colimit coefficients => G.map f)
    (colimit.w coefficients step)
  have hmap : G.map (coefficients.map step) ≫ G.map (colimit.ι coefficients 1) =
      G.map (colimit.ι coefficients 0) :=
    (G.map_comp (coefficients.map step) (colimit.ι coefficients 1)).symm.trans h
  have hv := congrArg (fun f : T ⟶ G.obj (colimit coefficients) => f.hom xi) hmap
  change (G.map (colimit.ι coefficients 1)).hom
      ((G.map (coefficients.map step)).hom xi) =
    (G.map (colimit.ι coefficients 0)).hom xi at hv
  have hzero : (G.map (coefficients.map step)).hom xi = 0 :=
    (congrArg (fun f : X ⟶ X => (G.map f).hom xi) coefficient_step).trans scalar_kills_xi
  exact hv.symm.trans ((congrArg (G.map (colimit.ι coefficients 1)).hom hzero).trans
    (G.map (colimit.ι coefficients 1)).hom.map_zero)

private lemma tor_colimit_injection_zero : (colimit.ι (coefficients ⋙ G) 0).hom xi = 0 := by
  have h := congrArg (fun f : T ⟶ colimit (coefficients ⋙ G) => f.hom xi)
    (colimit.w (coefficients ⋙ G) step)
  change (colimit.ι (coefficients ⋙ G) 1).hom
      (((coefficients ⋙ G).map step).hom xi) =
    (colimit.ι (coefficients ⋙ G) 0).hom xi at h
  rw [tor_step, map_zero] at h
  exact h.symm

example (n : ℕ) : ¬ Nonempty (IsTerminal n) := by
  intro ⟨h⟩
  have hn : n + 1 ≤ n := leOfHom (h.from (n + 1))
  omega

example : IsFiltered ℕ := inferInstance

example : xi ≠ 0 ∧ detector.hom xi = op (3 : ZMod 6) := ⟨xi_ne_zero, detector_xi⟩

example : (coefficients.map step).hom (op (1 : ZMod 6)) ≠ 0 := by
  rw [coefficient_step]
  intro h
  have hz := congrArg (fun x : X => x.unop) h
  exact (by decide : (2 : ZMod 6) ≠ 0) hz

example : coefficients.map step ≠ 𝟙 X := by
  intro h
  have hx : (coefficients.map step).hom oneX = oneX :=
    congrArg (fun f : X ⟶ X => f.hom oneX) h
  have hx' : op (2 : ZMod 6) = op (1 : ZMod 6) := coefficient_step_value.symm.trans hx
  exact (by decide : (2 : ZMod 6) ≠ 1) (congrArg MulOpposite.unop hx')

example : ((coefficients ⋙ G).map step).hom xi = 0 := tor_step

example : (G.map (colimit.ι coefficients 0)).hom xi = 0 := derived_injection_zero

example : (colimit.ι (coefficients ⋙ G) 0).hom xi = 0 := tor_colimit_injection_zero

example :
    coefficientColimitComparison.hom.hom ((G.map (colimit.ι coefficients 0)).hom xi) =
      (colimit.ι (coefficients ⋙ G) 0).hom xi := by
  have h := F.map_ι_leftDerivedBifunctorCoefficientColimitIso_hom
    (hF := hF) ℕ Y 1 coefficients 0
  exact congrArg (fun f : T ⟶ colimit (coefficients ⋙ G) => f.hom xi) h

example : coefficientColimitComparison.hom.hom
    ((G.map (colimit.ι coefficients 0)).hom xi) = 0 := by
  rw [derived_injection_zero, map_zero]

example : coefficientColimitComparison.inv.hom
    ((colimit.ι (coefficients ⋙ G) 0).hom xi) =
      (G.map (colimit.ι coefficients 0)).hom xi := by
  have h := F.ι_leftDerivedBifunctorCoefficientColimitIso_inv
    (hF := hF) ℕ Y 1 coefficients 0
  exact congrArg (fun f : T ⟶ G.obj (colimit coefficients) => f.hom xi) h

/-!
The pair diagram has transitions `diag(1, 2)`. The first inclusion carries the
already computed kernel-of-two class `3` to `(3, 0)`, which survives. The second
inclusion carries it to `(0, 3)`, which the next transition kills. Projection
onto the first coordinate defines actual cocones, and hence maps out of both
colimits. Their detectors read the surviving class as `1` in `ZMod 2`.
-/

namespace ProductDiagram

private abbrev pairCoefficient : C := X ⊞ X
private abbrev pairTor : C := G.obj pairCoefficient
private abbrev inl : X ⟶ pairCoefficient := biprod.inl
private abbrev inr : X ⟶ pairCoefficient := biprod.inr
private abbrev fst : pairCoefficient ⟶ X := biprod.fst
private abbrev snd : pairCoefficient ⟶ X := biprod.snd

private def diagram : ℕ ⥤ C where
  obj _ := pairCoefficient
  map f := biprod.map (𝟙 X) (coefficients.map f)
  map_id n := by
    apply biprod.hom_ext
    · exact (biprod.map_fst (𝟙 X) (coefficients.map (𝟙 n))).trans
        ((Category.comp_id fst).trans (Category.id_comp fst).symm)
    · exact (biprod.map_snd (𝟙 X) (coefficients.map (𝟙 n))).trans
        ((congrArg (fun f : X ⟶ X => snd ≫ f) (coefficients.map_id n)).trans
          ((Category.comp_id snd).trans (Category.id_comp snd).symm))
  map_comp {n m k} (f : n ⟶ m) (g : m ⟶ k) := by
    let mf : pairCoefficient ⟶ pairCoefficient := biprod.map (𝟙 X) (coefficients.map f)
    let mg : pairCoefficient ⟶ pairCoefficient := biprod.map (𝟙 X) (coefficients.map g)
    let mfg : pairCoefficient ⟶ pairCoefficient := biprod.map (𝟙 X) (coefficients.map (f ≫ g))
    have h0f : mf ≫ fst = fst :=
      (biprod.map_fst (𝟙 X) (coefficients.map f)).trans (Category.comp_id fst)
    have h0g : mg ≫ fst = fst :=
      (biprod.map_fst (𝟙 X) (coefficients.map g)).trans (Category.comp_id fst)
    have h0fg : mfg ≫ fst = fst :=
      (biprod.map_fst (𝟙 X) (coefficients.map (f ≫ g))).trans (Category.comp_id fst)
    have h1f : mf ≫ snd = snd ≫ coefficients.map f :=
      biprod.map_snd (𝟙 X) (coefficients.map f)
    have h1g : mg ≫ snd = snd ≫ coefficients.map g :=
      biprod.map_snd (𝟙 X) (coefficients.map g)
    have h1fg : mfg ≫ snd = snd ≫ coefficients.map (f ≫ g) :=
      biprod.map_snd (𝟙 X) (coefficients.map (f ≫ g))
    change mfg = mf ≫ mg
    apply biprod.hom_ext
    · have hr : (mf ≫ mg) ≫ fst = fst :=
        (Category.assoc mf mg fst).trans
          ((congrArg (fun u : pairCoefficient ⟶ X => mf ≫ u) h0g).trans h0f)
      exact h0fg.trans hr.symm
    · have hr : (mf ≫ mg) ≫ snd = snd ≫ (coefficients.map f ≫ coefficients.map g) :=
        (Category.assoc mf mg snd).trans
          ((congrArg (fun u : pairCoefficient ⟶ X => mf ≫ u) h1g).trans
            ((Category.assoc mf snd (coefficients.map g)).symm.trans
              ((congrArg (fun u : pairCoefficient ⟶ X => u ≫ coefficients.map g) h1f).trans
                (Category.assoc snd (coefficients.map f) (coefficients.map g)))))
      exact h1fg.trans
        ((congrArg (fun u : X ⟶ X => snd ≫ u) (coefficients.map_comp f g)).trans hr.symm)

private def survivor : pairTor := (G.map inl).hom xi
private def dying : pairTor := (G.map inr).hom xi

private lemma first_survivor : (G.map fst).hom survivor = xi := by
  have h : G.map inl ≫ G.map fst = 𝟙 T :=
    (G.map_comp inl fst).symm.trans
      ((congrArg (fun f : X ⟶ X => G.map f) biprod.inl_fst).trans (G.map_id X))
  exact ConcreteCategory.congr_hom h xi

private lemma second_survivor : (G.map snd).hom survivor = 0 := by
  have h : G.map inl ≫ G.map snd = 0 :=
    (G.map_comp inl snd).symm.trans
      ((congrArg (fun f : X ⟶ X => G.map f) biprod.inl_snd).trans (by
        simp only [Functor.map_zero]))
  exact ConcreteCategory.congr_hom h xi

private lemma first_dying : (G.map fst).hom dying = 0 := by
  have h : G.map inr ≫ G.map fst = 0 :=
    (G.map_comp inr fst).symm.trans
      ((congrArg (fun f : X ⟶ X => G.map f) biprod.inr_fst).trans (by
        simp only [Functor.map_zero]))
  exact ConcreteCategory.congr_hom h xi

private lemma second_dying : (G.map snd).hom dying = xi := by
  have h : G.map inr ≫ G.map snd = 𝟙 T :=
    (G.map_comp inr snd).symm.trans
      ((congrArg (fun f : X ⟶ X => G.map f) biprod.inr_snd).trans (G.map_id X))
  exact ConcreteCategory.congr_hom h xi

private def coordinates (z : pairTor) : ZMod 6 × ZMod 6 :=
  ((detector.hom ((G.map fst).hom z)).unop,
    (detector.hom ((G.map snd).hom z)).unop)

private lemma survivor_coordinates : coordinates survivor = (3, 0) := by
  change ((detector.hom ((G.map fst).hom survivor)).unop,
    (detector.hom ((G.map snd).hom survivor)).unop) = _
  rw [first_survivor, second_survivor, detector_xi, detector.hom.map_zero]
  rfl

private lemma dying_coordinates : coordinates dying = (0, 3) := by
  change ((detector.hom ((G.map fst).hom dying)).unop,
    (detector.hom ((G.map snd).hom dying)).unop) = _
  rw [first_dying, second_dying, detector_xi, detector.hom.map_zero]
  rfl

private lemma survivor_step : ((diagram ⋙ G).map step).hom survivor = survivor := by
  have h : inl ≫ diagram.map step = inl :=
    (biprod.inl_map (𝟙 X) (coefficients.map step)).trans (Category.id_comp inl)
  have hm : G.map inl ≫ G.map (diagram.map step) = G.map inl :=
    (G.map_comp inl (diagram.map step)).symm.trans
      (congrArg (fun f : X ⟶ pairCoefficient => G.map f) h)
  exact ConcreteCategory.congr_hom hm xi

private lemma dying_step : ((diagram ⋙ G).map step).hom dying = 0 := by
  have h : inr ≫ diagram.map step = coefficients.map step ≫ inr :=
    biprod.inr_map (𝟙 X) (coefficients.map step)
  have hm : G.map inr ≫ G.map (diagram.map step) = G.map (coefficients.map step) ≫ G.map inr :=
    (G.map_comp inr (diagram.map step)).symm.trans
      ((congrArg (fun f : X ⟶ pairCoefficient => G.map f) h).trans
        (G.map_comp (coefficients.map step) inr))
  have hv := ConcreteCategory.congr_hom hm xi
  exact hv.trans ((congrArg (G.map inr).hom tor_step).trans (G.map inr).hom.map_zero)

private def reduceRing : ZMod 6 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)

private lemma first_coefficient_value :
    fst.hom ((diagram.map step).hom (inl.hom oneX)) = oneX := by
  have h : inl ≫ diagram.map step = inl :=
    (biprod.inl_map (𝟙 X) (coefficients.map step)).trans (Category.id_comp inl)
  have hi : inl ≫ fst = 𝟙 X := biprod.inl_fst
  exact (congrArg fst.hom (ConcreteCategory.congr_hom h oneX)).trans
    (ConcreteCategory.congr_hom hi oneX)

private lemma second_coefficient_value :
    snd.hom ((diagram.map step).hom (inr.hom oneX)) = op (2 : ZMod 6) := by
  have hs : inr ≫ snd = 𝟙 X := biprod.inr_snd
  have h := ConcreteCategory.congr_hom
    (biprod.map_snd (𝟙 X) (coefficients.map step)) (inr.hom oneX)
  exact h.trans ((congrArg (coefficients.map step).hom
    (ConcreteCategory.congr_hom hs oneX)).trans coefficient_step_value)

private def reduction : X →+ ZMod 2 where
  toFun x := reduceRing x.unop
  map_zero' := reduceRing.map_zero
  map_add' x y := reduceRing.map_add x.unop y.unop

private def normalDetector : T →+ ZMod 2 := reduction.comp detector.hom.toAddMonoidHom

private lemma normal_xi : normalDetector xi = 1 := by
  have h := congrArg reduction detector_xi
  have hthree : reduction three = 1 :=
    (map_natCast reduceRing 3).trans (by decide)
  exact h.trans hthree

private def projectionCocone : Cocone diagram where
  pt := X
  ι :=
    { app _ := fst
      naturality {n m} (f : n ⟶ m) := biprod.map_fst (𝟙 X) (coefficients.map f) }

private def coefficientProjection : colimit diagram ⟶ X :=
  colimit.desc diagram projectionCocone

private abbrev torColimit : C := colimit (diagram ⋙ G)

private def torProjection : torColimit ⟶ T :=
  colimit.desc (diagram ⋙ G) (G.mapCocone projectionCocone)

private def originalImage : G.obj (colimit diagram) :=
  (G.map (colimit.ι diagram 0)).hom survivor

private def torImage : torColimit :=
  (colimit.ι (diagram ⋙ G) 0).hom survivor

private def originalDetector : G.obj (colimit diagram) →+ ZMod 2 :=
  normalDetector.comp (G.map coefficientProjection).hom.toAddMonoidHom

private def colimitDetector : torColimit →+ ZMod 2 :=
  normalDetector.comp torProjection.hom.toAddMonoidHom

private lemma original_projection : (G.map coefficientProjection).hom originalImage = xi := by
  have h : colimit.ι diagram 0 ≫ coefficientProjection = fst :=
    colimit.ι_desc projectionCocone 0
  have hm : G.map (colimit.ι diagram 0) ≫ G.map coefficientProjection = G.map fst :=
    (G.map_comp (colimit.ι diagram 0) coefficientProjection).symm.trans
      (congrArg (fun f : pairCoefficient ⟶ X => G.map f) h)
  exact (ConcreteCategory.congr_hom hm survivor).trans first_survivor

private lemma colimit_projection : torProjection.hom torImage = xi := by
  have h : colimit.ι (diagram ⋙ G) 0 ≫ torProjection = G.map fst :=
    colimit.ι_desc (G.mapCocone projectionCocone) 0
  exact (ConcreteCategory.congr_hom h survivor).trans first_survivor

private lemma original_detected : originalDetector originalImage = 1 :=
  (congrArg normalDetector original_projection).trans normal_xi

private lemma colimit_detected : colimitDetector torImage = 1 :=
  (congrArg normalDetector colimit_projection).trans normal_xi

private lemma original_ne_zero : originalImage ≠ 0 := by
  intro h
  exact one_ne_zero (original_detected.symm.trans
    ((congrArg originalDetector h).trans originalDetector.map_zero))

private lemma colimit_ne_zero : torImage ≠ 0 := by
  intro h
  exact one_ne_zero (colimit_detected.symm.trans
    ((congrArg colimitDetector h).trans colimitDetector.map_zero))

private def comparison : G.obj (colimit diagram) ≅ colimit (diagram ⋙ G) :=
  F.leftDerivedBifunctorCoefficientColimitIso (hF := hF) ℕ Y 1 diagram

private lemma comparison_survivor : comparison.hom.hom originalImage = torImage :=
  ConcreteCategory.congr_hom
    (F.map_ι_leftDerivedBifunctorCoefficientColimitIso_hom (hF := hF) ℕ Y 1 diagram 0) survivor

private lemma dying_colimit : (colimit.ι (diagram ⋙ G) 0).hom dying = 0 := by
  have h := ConcreteCategory.congr_hom (colimit.w (diagram ⋙ G) step) dying
  change (colimit.ι (diagram ⋙ G) 1).hom (((diagram ⋙ G).map step).hom dying) =
    (colimit.ι (diagram ⋙ G) 0).hom dying at h
  rw [dying_step, map_zero] at h
  exact h.symm

private lemma dying_original : (G.map (colimit.ι diagram 0)).hom dying = 0 := by
  have h := colimit.w diagram step
  have hm : G.map (diagram.map step) ≫ G.map (colimit.ι diagram 1) =
      G.map (colimit.ι diagram 0) :=
    (G.map_comp (diagram.map step) (colimit.ι diagram 1)).symm.trans
      (congrArg (fun f : pairCoefficient ⟶ colimit diagram => G.map f) h)
  have hv := ConcreteCategory.congr_hom hm dying
  exact hv.symm.trans
    ((congrArg (G.map (colimit.ι diagram 1)).hom dying_step).trans
      (G.map (colimit.ι diagram 1)).hom.map_zero)

example : coordinates survivor = (3, 0) ∧ coordinates dying = (0, 3) :=
  ⟨survivor_coordinates, dying_coordinates⟩

example : ((diagram ⋙ G).map step).hom survivor = survivor := survivor_step

example : ((diagram ⋙ G).map step).hom dying = 0 := dying_step

example : originalImage ≠ 0 ∧ originalDetector originalImage = 1 :=
  ⟨original_ne_zero, original_detected⟩

example : torImage ≠ 0 ∧ colimitDetector torImage = 1 := ⟨colimit_ne_zero, colimit_detected⟩

example : comparison.hom.hom originalImage = torImage := comparison_survivor

example : colimitDetector (comparison.hom.hom originalImage) = 1 :=
  (congrArg colimitDetector comparison_survivor).trans colimit_detected

example : comparison.inv.hom torImage = originalImage := by
  have h := ConcreteCategory.congr_hom
    (F.ι_leftDerivedBifunctorCoefficientColimitIso_inv (hF := hF) ℕ Y 1 diagram 0) survivor
  exact h

example : (G.map (colimit.ι diagram 0)).hom dying = 0 := dying_original

example : (colimit.ι (diagram ⋙ G) 0).hom dying = 0 := dying_colimit

example : comparison.hom.hom ((G.map (colimit.ι diagram 0)).hom dying) = 0 :=
  (congrArg comparison.hom.hom dying_original).trans comparison.hom.hom.map_zero

example : fst.hom ((diagram.map step).hom (inl.hom oneX)) = op (1 : ZMod 6) :=
  first_coefficient_value

example : snd.hom ((diagram.map step).hom (inr.hom oneX)) = op (2 : ZMod 6) :=
  second_coefficient_value

example : diagram.map step ≠ 𝟙 pairCoefficient := by
  intro h
  have hs : snd.hom (inr.hom oneX) = oneX :=
    ConcreteCategory.congr_hom (show inr ≫ snd = 𝟙 X from biprod.inr_snd) oneX
  have hv := congrArg
    (fun f : pairCoefficient ⟶ pairCoefficient => snd.hom (f.hom (inr.hom oneX))) h
  have he : op (2 : ZMod 6) = op (1 : ZMod 6) :=
    second_coefficient_value.symm.trans (hv.trans hs)
  exact (by decide : (2 : ZMod 6) ≠ 1) (congrArg MulOpposite.unop he)

end ProductDiagram

end MathlibExtTest.FilteredTorOne
