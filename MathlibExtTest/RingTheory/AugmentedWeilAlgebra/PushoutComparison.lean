/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.RingTheory.AugmentedWeilAlgebra.Pushout

/-!
The two maps out of the rational dual numbers send the square-zero generator to
opposite positions of two rank-two algebras. Read the stock comparison on a right
input and its inverse on a separately supplied left input.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AugmentedWeilAlgebra
open scoped TensorProduct

namespace MathlibExtTest.RingTheory.AugmentedWeilAlgebra.PushoutComparison

private abbrev A : AugmentedWeilAlgebra.{0} ℚ := finiteSquareZero ℚ 1
private abbrev B : AugmentedWeilAlgebra.{0} ℚ := finiteSquareZero ℚ 2
private abbrev F : AugmentedWeilAlgebra.{0} ℚ ⥤ CommAlgCat.{0} ℚ := forgetToCommAlgCat
private def direction (i : Fin 2) : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearMap.pi fun j ↦ if j = i then LinearMap.proj 0 else 0
private abbrev f : A ⟶ B := finiteSquareZeroMap ℚ (direction 0)
private abbrev g : A ⟶ B := finiteSquareZeroMap ℚ (direction 1)
private abbrev P := pushoutWeil f g
private abbrev T := tensorProduct ℚ B B
private abbrev ordinaryColimit := forgetToCommAlgCat_pushoutWeilIsColimit f g
private local instance : HasPushout f g := ⟨⟨⟨pushoutWeilCocone f g, pushoutWeilIsColimit f g⟩⟩⟩
private local instance : PreservesColimit (span f g) F := forgetToCommAlgCat_preservesPushout f g

private abbrev inl := F.map (pushoutWeilInl f g)
private abbrev inr := F.map (pushoutWeilInr f g)
private abbrev q := Ideal.Quotient.mkₐ ℚ (pushoutRelations f g)
private abbrev forward := pushoutComparison F f g
private abbrev backward := (PreservesPushout.iso F f g).inv

private theorem quotient_read {Z : Type} [CommRing Z] [Algebra ℚ Z]
    (l r : B.carrier →ₐ[ℚ] Z) (agree : l.comp (F.map f).hom = r.comp (F.map g).hom)
    (z : T.carrier) :
    quotientMediator f g l r agree (q z) = tensorMediator l r z := by
  have eval (m : T.carrier →ₐ[ℚ] Z)
      (kills : ∀ a : T.carrier, a ∈ pushoutRelations f g → m a = 0) :
      Ideal.Quotient.liftₐ (pushoutRelations f g) m kills (q z) = m z :=
    (Ideal.Quotient.liftₐ_apply (pushoutRelations f g) m kills (q z)).trans
      (Ideal.Quotient.lift_mk (pushoutRelations f g) (m : T.carrier →+* Z) kills)
  unfold quotientMediator
  exact eval _ _

private abbrev ordinaryChosen : PushoutCocone (F.map f) (F.map g) :=
  pushout.cocone (F.map f) (F.map g)
private abbrev mappedChosen : PushoutCocone (F.map f) (F.map g) :=
  PushoutCocone.mk (F.map (pushout.inl f g)) (F.map (pushout.inr f g)) (by
    simp only [← F.map_comp, pushout.condition])
private abbrev chosenOrdIso := colimit.isoColimitCocone ⟨_, ordinaryColimit⟩
private abbrev chosenAugIso := F.mapIso
  (colimit.isoColimitCocone ⟨pushoutWeilCocone f g, pushoutWeilIsColimit f g⟩)

private theorem ordLeft : ordinaryChosen.inl ≫ chosenOrdIso.hom = inl :=
  colimit.isoColimitCocone_ι_hom ⟨_, ordinaryColimit⟩ WalkingSpan.left
private theorem ordRight : ordinaryChosen.inr ≫ chosenOrdIso.hom = inr :=
  colimit.isoColimitCocone_ι_hom ⟨_, ordinaryColimit⟩ WalkingSpan.right
private theorem augLeft : mappedChosen.inl ≫ chosenAugIso.hom = inl := by
  let e : Limits.pushout f g ≅ P :=
    colimit.isoColimitCocone ⟨pushoutWeilCocone f g, pushoutWeilIsColimit f g⟩
  have h : pushout.inl f g ≫ e.hom = pushoutWeilInl f g :=
    colimit.isoColimitCocone_ι_hom ⟨pushoutWeilCocone f g, pushoutWeilIsColimit f g⟩
      WalkingSpan.left
  exact (F.map_comp (pushout.inl f g) e.hom).symm.trans
    (congrArg (fun m : B ⟶ P ↦ F.map m) h)
private theorem augRight : mappedChosen.inr ≫ chosenAugIso.hom = inr := by
  let e : Limits.pushout f g ≅ P :=
    colimit.isoColimitCocone ⟨pushoutWeilCocone f g, pushoutWeilIsColimit f g⟩
  have h : pushout.inr f g ≫ e.hom = pushoutWeilInr f g :=
    colimit.isoColimitCocone_ι_hom ⟨pushoutWeilCocone f g, pushoutWeilIsColimit f g⟩
      WalkingSpan.right
  exact (F.map_comp (pushout.inr f g) e.hom).symm.trans
    (congrArg (fun m : B ⟶ P ↦ F.map m) h)

private def ordinaryWitness : IsColimit ordinaryChosen :=
  ordinaryColimit.ofIsoColimit (PushoutCocone.ext chosenOrdIso ordLeft ordRight).symm
private def mappedWitness : IsColimit mappedChosen :=
  ordinaryColimit.ofIsoColimit (PushoutCocone.ext chosenAugIso augLeft augRight).symm

private theorem desc_read (s : PushoutCocone (F.map f) (F.map g)) (j : s.pt ⟶ F.obj P)
    (hl : s.inl ≫ j = inl) (hr : s.inr ≫ j = inr) (x y : B.carrier) :
    j.hom ((ordinaryColimit.desc s).hom (q (x ⊗ₜ[ℚ] y))) = q (x ⊗ₜ[ℚ] y) := by
  let l : B.carrier →ₐ[ℚ] s.pt := s.inl.hom
  let r : B.carrier →ₐ[ℚ] s.pt := s.inr.hom
  have agree : l.comp (F.map f).hom = r.comp (F.map g).hom :=
    congrArg CommAlgCat.Hom.hom s.condition
  change j.hom (quotientMediator f g l r agree (q (x ⊗ₜ[ℚ] y))) = _
  refine (congrArg j.hom (quotient_read l r agree (x ⊗ₜ[ℚ] y))).trans ?_
  have ht : tensorMediator l r (x ⊗ₜ[ℚ] y) = l x * r y :=
    Algebra.TensorProduct.lift_tmul l r (fun _ _ ↦ Commute.all _ _) x y
  have hx : j.hom (l x) = q (x ⊗ₜ[ℚ] (1 : B.carrier)) :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hl) x
  have hy : j.hom (r y) = q ((1 : B.carrier) ⊗ₜ[ℚ] y) :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hr) y
  let p : T.carrier := x ⊗ₜ[ℚ] (1 : B.carrier)
  let t : T.carrier := (1 : B.carrier) ⊗ₜ[ℚ] y
  have ht' : p * t = x ⊗ₜ[ℚ] y := by
    change (x ⊗ₜ[ℚ] (1 : B.carrier)) * ((1 : B.carrier) ⊗ₜ[ℚ] y) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  exact (congrArg j.hom ht).trans ((map_mul j.hom _ _).trans
    ((congrArg₂ (· * ·) hx hy).trans ((map_mul q p t).symm.trans (congrArg q ht'))))

private def swapDirections : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearMap.pi fun j ↦ LinearMap.proj j.rev
private abbrev swap : B ⟶ B := finiteSquareZeroMap ℚ swapDirections
private abbrev swapAlg : B.carrier →ₐ[ℚ] B.carrier := (F.map swap).hom
private abbrev idAlg := AlgHom.id ℚ B.carrier

private theorem swap_agrees : g ≫ swap = f := by
  rw [← finiteSquareZeroMap_comp]
  congr 1
  ext x j
  fin_cases j <;> rfl

private theorem agree : idAlg.comp (F.map f).hom = swapAlg.comp (F.map g).hom :=
  congrArg (fun h : A ⟶ B ↦ (F.map h).hom) swap_agrees.symm

private def observe : P.carrier →ₐ[ℚ] B.carrier := quotientMediator f g idAlg swapAlg agree
private def coords (a : B.carrier) : ℚ × ℚ × ℚ := (a.down.fst, a.down.snd 0, a.down.snd 1)
private def rightSample : B.carrier := ULift.up (3, ![4, 5])
private def leftSample : B.carrier := ULift.up (7, ![11, 13])
private abbrev ordinaryInput : ordinaryChosen.pt := ordinaryChosen.inr.hom rightSample
private abbrev augmentedInput : mappedChosen.pt := mappedChosen.inl.hom leftSample

/-- Read the right input in the original ordinary pushout and then through the stock comparison. -/
example : coords (observe (chosenAugIso.hom.hom (forward.hom ordinaryInput))) = (3, 5, 4) := by
  let z : T.carrier := (1 : B.carrier) ⊗ₜ[ℚ] rightSample
  have input : chosenOrdIso.hom.hom ordinaryInput = q z :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom ordRight) rightSample
  have normalize : (colimit.isColimit (span (F.map f) (F.map g))) = ordinaryWitness :=
    Subsingleton.elim _ _
  change coords (observe (chosenAugIso.hom.hom
    (((colimit.isColimit (span (F.map f) (F.map g))).desc mappedChosen).hom ordinaryInput))) = _
  rw [normalize]
  change coords (observe (chosenAugIso.hom.hom
    ((ordinaryColimit.desc mappedChosen).hom (chosenOrdIso.hom.hom ordinaryInput)))) = _
  have calcValue := (congrArg (fun t : P.carrier ↦
    chosenAugIso.hom.hom ((ordinaryColimit.desc mappedChosen).hom t)) input).trans
      (desc_read mappedChosen chosenAugIso.hom augLeft augRight 1 rightSample)
  have h : tensorMediator idAlg swapAlg z = swapAlg rightSample :=
    (Algebra.TensorProduct.lift_tmul idAlg swapAlg (fun _ _ ↦ Commute.all _ _) 1 rightSample).trans
      (one_mul _)
  refine (congrArg coords ((congrArg observe calcValue).trans
    ((quotient_read idAlg swapAlg agree z).trans h))).trans ?_
  change (((F.map (finiteSquareZeroMap ℚ swapDirections)).hom rightSample).down.fst,
    ((F.map (finiteSquareZeroMap ℚ swapDirections)).hom rightSample).down.snd 0,
    ((F.map (finiteSquareZeroMap ℚ swapDirections)).hom rightSample).down.snd 1) = _
  simp only [finiteSquareZeroMap_apply, TrivSqZeroExt.fst_map, TrivSqZeroExt.snd_map,
    swapDirections, LinearMap.pi_apply]
  rfl

/-- Read an independent left input through the inverse of the stock isomorphism. -/
example : coords (observe (chosenOrdIso.hom.hom (backward.hom augmentedInput))) = (7, 11, 13) := by
  let z : T.carrier := leftSample ⊗ₜ[ℚ] (1 : B.carrier)
  have input : chosenAugIso.hom.hom augmentedInput = q z :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom augLeft) leftSample
  have normalize : isColimitOfHasPushoutOfPreservesColimit F f g = mappedWitness :=
    Subsingleton.elim _ _
  change coords (observe (chosenOrdIso.hom.hom
    (((isColimitOfHasPushoutOfPreservesColimit F f g).desc ordinaryChosen).hom augmentedInput))) = _
  rw [normalize]
  change coords (observe (chosenOrdIso.hom.hom
    ((ordinaryColimit.desc ordinaryChosen).hom (chosenAugIso.hom.hom augmentedInput)))) = _
  have calcValue := (congrArg (fun t : P.carrier ↦
    chosenOrdIso.hom.hom ((ordinaryColimit.desc ordinaryChosen).hom t)) input).trans
      (desc_read ordinaryChosen chosenOrdIso.hom ordLeft ordRight leftSample 1)
  have h : tensorMediator idAlg swapAlg z = leftSample :=
    (Algebra.TensorProduct.lift_tmul idAlg swapAlg (fun _ _ ↦ Commute.all _ _) leftSample 1).trans
      ((congrArg (fun a : B.carrier ↦ leftSample * a) (map_one swapAlg)).trans (mul_one _))
  exact (congrArg coords ((congrArg observe calcValue).trans
    ((quotient_read idAlg swapAlg agree z).trans h))).trans rfl

end MathlibExtTest.RingTheory.AugmentedWeilAlgebra.PushoutComparison
