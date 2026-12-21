/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SingularHomology.TorusWedgeQuotient
public import MathlibExt.AlgebraicTopology.SingularHomology.TorusPunctureLocal
public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.IntegralGroups
import MathlibExt.Topology.Sphere.StandardCover
import Mathlib.Tactic

/-! # Top homology of the torus wedge collapse -/
noncomputable section
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicTopology Topology Metric TopPair
namespace TorusWedge
local notation "𝕋" => UnitAddCircle × UnitAddCircle
local notation "S" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "W" => CyclicWedgeCover.base (0 : UnitAddCircle)
private abbrev R := relativeSingularHomologyFunctor.{0} AddCommGrpCat.{0} (AddCommGrpCat.of ℤ) 2
private abbrev F := singularHomologyℤFunctor 2
private abbrev rel (P : TopPair.{0}) :=
  singularHomologyPairQuotientMap AddCommGrpCat (AddCommGrpCat.of ℤ) P 2
private def puncture {X : Type} [TopologicalSpace X] (x : X) :=
  TopPair.ofSubset (X := TopCat.of X) ({x}ᶜ : Set X)
private lemma sphere_local (s : S) : IsIso (rel (puncture s)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : ContractibleSpace (puncture s).snd := contractibleSpace_sphere_compl_singleton 2 s
  let seq := singularPairShortComplex_shortExact AddCommGrpCat (AddCommGrpCat.of ℤ) (puncture s)
  have hi := isZero_singularHomologyℤ_of_contractible 2 (by decide) (puncture s).snd
  have lo := isZero_singularHomologyℤ_of_contractible 1 (by decide) (puncture s).snd
  have : Mono (rel (puncture s)) := (seq.homology_exact₂ 2).mono_g (hi.eq_of_src _ _)
  have z := (seq.homology_exact₁ 2 1 rfl).mono_g_iff.mp (lo.mono _)
  have : Epi (rel (puncture s)) := (seq.homology_exact₃ 2 1 rfl).epi_f z
  exact isIso_of_mono_of_epi _

/-- **Collapsing the coordinate wedge of the torus induces an isomorphism on second homology.**
Let a quotient map from the two-torus onto the two-sphere identify all points of the two
coordinate circles through zero to a single point and make no further identifications.
Its induced map on ordinary integral second singular homology is an isomorphism.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022,
§2.2, Exercise 12, p. 156. Independence of the sphere identification is derived here. -/
public theorem collapse_iso (q : C(𝕋, S)) (hq : IsQuotientMap q)
    (h : ∀ x y, q x = q y ↔ x = y ∨ x ∈ W ∧ y ∈ W) :
    IsIso ((singularHomologyℤFunctor 2).map (TopCat.ofHom q)) := by
  let s := q (0, 0); let U : Set S := {s}ᶜ; let A := q ⁻¹' U
  have zero : ((0, 0) : 𝕋) ∈ W := Or.inl rfl
  have away : ∀ {z}, z ∈ A → z ∉ W := fun {z} hz hw ↦ hz ((h ..).mpr (Or.inr ⟨hw, zero⟩))
  have inj {a b : 𝕋} (ha : a ∈ A) (e : q a = q b) : a = b :=
    ((h ..).mp e).resolve_right (fun hh ↦ away ha hh.1)
  have ou : IsOpen U := isClosed_singleton.isOpen_compl
  have ho : IsHomeomorph (q.restrictPreimage U) := isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨hq.restrictPreimage_isOpen ou, fun a _ e ↦ Subtype.ext (inj a.2 (congrArg Subtype.val e))⟩
  have nne : -s ≠ s := (ne_neg_of_mem_unit_sphere ℝ s).symm
  obtain ⟨c, hc⟩ := hq.surjective (-s)
  let a : A := ⟨c, show q c ≠ s from hc ▸ nne⟩
  let Q := TopCat.ofHom q
  let i := TopCat.subspaceIncl (X := TopCat.of 𝕋) A; let g := i ≫ Q
  have oi : IsOpenEmbedding i := (ou.preimage q.continuous).isOpenEmbedding_subtypeVal
  have og : IsOpenEmbedding g := ou.isOpenEmbedding_subtypeVal.comp ho.isOpenEmbedding
  let m := puncturedPairMap Q c (fun z ne e ↦ ne (inj a.2 e.symm).symm)
  let l := puncturedPairMap i a (fun _ ↦ oi.injective.ne)
  let r := puncturedPairMap g a (fun _ ↦ og.injective.ne)
  have hl : IsIso (R.map l) :=
    isIso_localSingularHomologyMap_of_isOpenEmbedding _ 2 i oi a isClosed_singleton
  have hr : IsIso (R.map r) :=
    isIso_localSingularHomologyMap_of_isOpenEmbedding _ 2 g og a isClosed_singleton
  have eq : l ≫ m = r := by ext <;> rfl
  have hm : IsIso (R.map m) := @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ hl hr
    ((R.map_comp l m).symm.trans (congrArg R.map eq))
  have comp : IsIso (F.map Q ≫ rel (puncture (q c))) :=
    (singularHomologyPairQuotientMap_naturality AddCommGrpCat (AddCommGrpCat.of ℤ) 2 m) ▸
      IsIso.comp_isIso' (torus_local_two c) hm
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ (sphere_local (q c)) comp rfl

private def sphereTwo : singularHomologyℤ 2 (TopCat.of S) ≅ AddCommGrpCat.of ℤ :=
  F.mapIso (TopCat.isoOfHomeo (Homeomorph.ulift.{0}.symm : S ≃ₜ TopCat.sphere.{0} 2)) ≪≫
    singularHomologySphereIntegralIso 2 2 ≪≫ eqToIso (by simp)
private lemma const_zero {X : Type} [TopologicalSpace X] (s : S) :
    F.map (TopCat.ofHom (ContinuousMap.const X s)) = 0 := by
  let a : TopCat.of X ⟶ TopCat.of Unit := TopCat.ofHom (ContinuousMap.const X ())
  let b : TopCat.of Unit ⟶ TopCat.of S := TopCat.ofHom (ContinuousMap.const Unit s)
  change F.map (a ≫ b) = 0
  rw [F.map_comp]; exact (congrArg (· ≫ F.map b)
    ((isZero_singularHomologyℤ_of_contractible 2 (by decide) Unit).eq_of_tgt
      (F.map a) 0)).trans Limits.zero_comp
private lemma nonnull {X : Type} [TopologicalSpace X] (f : C(X, S))
    (hf : IsIso (F.map (TopCat.ofHom f))) : ¬ f.Nullhomotopic := by
  rintro ⟨s, ⟨H⟩⟩
  have zero := (singularHomologyℤ_map_eq_of_homotopy 2 (f := TopCat.ofHom f)
    (g := TopCat.ofHom (ContinuousMap.const X s)) H).trans (const_zero s)
  let e := sphereTwo.addCommGroupIsoToAddEquiv
  obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso (F.map (TopCat.ofHom f))).2 (e.symm 1)
  have v : e.symm 1 = 0 := hx.symm.trans (ConcreteCategory.congr_hom zero x)
  exact one_ne_zero ((e.apply_symm_apply 1).symm.trans ((congrArg e v).trans (map_zero e)))

/-- **The wedge-collapse map of the two-torus is not nullhomotopic.**
Collapsing just the two coordinate circles to one point gives a map onto the sphere
that is not homotopic to any constant map.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022,
§2.2, Exercise 12, p. 156. -/
public theorem not_null (q : C(𝕋, S)) (hq : IsQuotientMap q)
    (h : ∀ x y, q x = q y ↔ x = y ∨ x ∈ W ∧ y ∈ W) : ¬ q.Nullhomotopic :=
  nonnull q (collapse_iso q hq h)

/-- **No map from the two-torus to the two-sphere has a homotopy right inverse.**
For any continuous maps in the two directions, their composite starting on the sphere
is not homotopic to its identity. This includes every identification of the wedge
quotient with the sphere.

Source: Derived from the two assertions posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022,
§2.2, Exercise 12, p. 156. -/
public theorem no_right_inverse (q : C(𝕋, S)) (r : C(S, 𝕋)) : ¬ (q.comp r).Homotopic (.id S) := by
  intro h; let s := northPt 2
  have z : r.Nullhomotopic := ⟨r s, (reverse_null r s).homotopic⟩
  have qz := z.comp_right q
  exact nonnull (.id S) (by change IsIso (F.map (𝟙 (TopCat.of S))); infer_instance)
    ⟨qz.choose, h.symm.trans qz.choose_spec⟩

end TorusWedge
end
