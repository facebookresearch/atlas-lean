/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic

/-! # Independent arrays and reassociation of products -/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- For a finite family of independently distributed pairs of random variables, if the two
almost everywhere measurable entries within each pair are independent, then the two arrays
of first and second entries are independent.

Source: derived here. -/
theorem indepFun_pi_of_indepFun_pairs {ι X Y Ω : Type*} [Finite ι]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ι → Ω → X} {G : ι → Ω → Y}
    (hpair : iIndepFun (fun i ω => (F i ω, G i ω)) P)
    (hf : ∀ i, AEMeasurable (F i) P) (hg : ∀ i, AEMeasurable (G i) P)
    (hi : ∀ i, IndepFun (F i) (G i) P) :
    IndepFun (fun ω i => F i ω) (fun ω i => G i ω) P := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let A := fun i => P.map (F i)
  let B := fun i => P.map (G i)
  let e := MeasurableEquiv.arrowProdEquivProdArrow X Y ι
  have ha (i : ι) : IsProbabilityMeasure (A i) :=
    (Measure.isProbabilityMeasure_map_iff (hf i)).mpr inferInstance
  have hb (i : ι) : IsProbabilityMeasure (B i) :=
    (Measure.isProbabilityMeasure_map_iff (hg i)).mpr inferInstance
  have hfpi := (hpair.comp (fun _ => Prod.fst) (fun _ => measurable_fst)).map_fun_eq_pi_map hf
  have hgpi := (hpair.comp (fun _ => Prod.snd) (fun _ => measurable_snd)).map_fun_eq_pi_map hg
  have hpp : P.map (fun ω i => (F i ω, G i ω)) = Measure.pi (fun i => (A i).prod (B i)) := by
    rw [hpair.map_fun_eq_pi_map (fun i => (hf i).prodMk (hg i))]
    congr 1
    funext i
    exact (hi i).map_prod_eq_prod_map_map (hf i) (hg i)
  have hF : AEMeasurable (fun ω i => F i ω) P := aemeasurable_pi_iff.2 hf
  have hG : AEMeasurable (fun ω i => G i ω) P := aemeasurable_pi_iff.2 hg
  refine (indepFun_iff_map_prod_eq_prod_map_map hF hG).2 ?_
  change P.map (e ∘ fun ω i => (F i ω, G i ω)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
    (aemeasurable_pi_iff.2 fun i => (hf i).prodMk (hg i)), hpp]
  exact (measurePreserving_arrowProdEquivProdArrow X Y ι A B).map_eq.trans
    (congrArg₂ Measure.prod hfpi.symm hgpi.symm)

/-- If an almost everywhere measurable variable is independent of the pair of two other
almost everywhere measurable variables, which are themselves independent, then the first
two variables as a pair are independent of the third.

Source: derived here. -/
theorem indepFun_prod_assoc {X Y Z Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → X} {y : Ω → Y} {z : Ω → Z}
    (hx : AEMeasurable x P) (hy : AEMeasurable y P) (hz : AEMeasurable z P)
    (hxyz : IndepFun x (fun ω => (y ω, z ω)) P) (hyz : IndepFun y z P) :
    IndepFun (fun ω => (x ω, y ω)) z P := by
  let A := P.map x
  let B := P.map y
  let C := P.map z
  have hB : IsProbabilityMeasure B := (Measure.isProbabilityMeasure_map_iff hy).mpr inferInstance
  have hC : IsProbabilityMeasure C := (Measure.isProbabilityMeasure_map_iff hz).mpr inferInstance
  let e : (X × Y) × Z ≃ᵐ X × Y × Z := MeasurableEquiv.prodAssoc
  have hall : P.map (fun ω => (x ω, y ω, z ω)) = A.prod (B.prod C) := by
    rw [hxyz.map_prod_eq_prod_map_map hx (hy.prodMk hz), hyz.map_prod_eq_prod_map_map hy hz]
  have hmy : P.map (fun ω => (x ω, y ω)) = A.prod B := by
    have hxy := hxyz.comp measurable_id (measurable_fst : Measurable (Prod.fst : Y × Z → Y))
    exact hxy.map_prod_eq_prod_map_map hx hy
  refine (indepFun_iff_map_prod_eq_prod_map_map (hx.prodMk hy) hz).2 ?_
  rw [hmy, ← (measurePreserving_prodAssoc A B C).symm.map_eq, ← hall]
  exact (AEMeasurable.map_map_of_aemeasurable e.symm.measurable.aemeasurable
    (hx.prodMk (hy.prodMk hz))).symm

end ProbabilityTheory
