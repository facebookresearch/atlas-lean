/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SingularHomology.Local
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeBaseCases
import MathlibExt.Topology.Hurewicz
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-! # Power germs and the local homology of the complex plane -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Topology Function Set
open MathlibExt.Topology.HurewiczWanted.Topology.Hurewicz
open scoped unitInterval
namespace ComplexPlaneDegree

private def coord {X A : Type} [TopologicalSpace X] [PathConnectedSpace X] [AddCommGroup A]
    (x : X) (e : FundamentalGroup X x ≃* Multiplicative A) : IntegralHomology 1 X ≃+ A :=
  let h := hurewicz_h1_abelianization X x
  h.some.symm.trans ((e.abelianizationCongr.trans Group.Abelianization.equivOfComm.symm).toAdditive)

private def circle : IntegralHomology 1 UnitAddCircle ≃+ ℤ :=
  coord (0 : UnitAddCircle) (AddCircle.windingNumberIso 0)

private def prodLoops : FundamentalGroup (UnitAddCircle × UnitAddCircle) (0, 0) ≃*
    FundamentalGroup UnitAddCircle 0 × FundamentalGroup UnitAddCircle 0 where
  toFun g := (.of (Path.Homotopic.projLeft g.asHom), .of (Path.Homotopic.projRight g.asHom))
  invFun g := .of (Path.Homotopic.prod g.1.asHom g.2.asHom)
  left_inv g := End.ext (Path.Homotopic.prod_projLeft_projRight g.asHom)
  right_inv _ := Prod.ext (End.ext (Path.Homotopic.projLeft_prod ..))
    (End.ext (Path.Homotopic.projRight_prod ..))
  map_mul' a b := Prod.ext ((FundamentalGroup.map ContinuousMap.fst (0, 0)).map_mul a b)
    ((FundamentalGroup.map ContinuousMap.snd (0, 0)).map_mul a b)

private def torus : IntegralHomology 1 (UnitAddCircle × UnitAddCircle) ≃+ ℤ × ℤ :=
  coord (0, 0) (prodLoops.trans
    (((AddCircle.windingNumberIso 0).prodCongr (AddCircle.windingNumberIso 0)).trans
      (MulEquiv.prodMultiplicative ℤ ℤ).symm))

private def push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :=
  (((singularHomologyFunctor AddCommGrpCat 1).obj (AddCommGrpCat.of ℤ)).map (TopCat.ofHom f)).hom

private lemma push_comp {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] (g : C(Y, B)) (f : C(X, Y)) (x : IntegralHomology 1 X) :
    push (g.comp f) x = push g (push f x) :=
  ConcreteCategory.congr_hom (((singularHomologyFunctor _ 1).obj (AddCommGrpCat.of ℤ)).map_comp
    (TopCat.ofHom f) (TopCat.ofHom g)) x

private lemma push_id {X : Type} [TopologicalSpace X] (x : IntegralHomology 1 X) :
    push (ContinuousMap.id X) x = x :=
  ConcreteCategory.congr_hom (((singularHomologyFunctor _ 1).obj (AddCommGrpCat.of ℤ)).map_id _) x

private lemma push_const (x : IntegralHomology 1 UnitAddCircle) :
    push (ContinuousMap.const UnitAddCircle (0 : UnitAddCircle)) x = 0 := by
  let a := ContinuousMap.const UnitAddCircle PUnit.unit
  let b := ContinuousMap.const PUnit (0 : UnitAddCircle)
  change push (b.comp a) x = 0; rw [push_comp]
  have h := isZero_singularHomology_of_contractible AddCommGrpCat (AddCommGrpCat.of ℤ) 1
    (by decide) PUnit
  let H := (singularHomologyFunctor AddCommGrpCat 1).obj (AddCommGrpCat.of ℤ)
  have zero : push a x = 0 :=
    ConcreteCategory.congr_hom (h.eq_zero_of_tgt (H.map (TopCat.ofHom a))) x
  rw [zero, map_zero]

private abbrev i₁ : C(UnitAddCircle, UnitAddCircle × UnitAddCircle) :=
  (ContinuousMap.id UnitAddCircle).prodMk (.const _ 0)
private abbrev i₂ : C(UnitAddCircle, UnitAddCircle × UnitAddCircle) :=
  (ContinuousMap.const _ 0).prodMk (.id UnitAddCircle)
private abbrev proj : IntegralHomology 1 (UnitAddCircle × UnitAddCircle) →+
    IntegralHomology 1 UnitAddCircle × IntegralHomology 1 UnitAddCircle :=
  (push ContinuousMap.fst).prod (push ContinuousMap.snd)
private lemma axes (x y : IntegralHomology 1 UnitAddCircle) :
    proj (push i₁ x + push i₂ y) = (x, y) := by
  ext <;> dsimp only [proj, AddMonoidHom.prod_apply] <;> rw [map_add]
  · rw [← push_comp, ← push_comp]
    exact (congrArg₂ (· + ·) (push_id x) (push_const y)).trans (add_zero _)
  · rw [← push_comp, ← push_comp]
    exact (congrArg₂ (· + ·) (push_const x) (push_id y)).trans (zero_add _)

-- The projection map is split surjective between groups both isomorphic to ℤ². An
-- arbitrary Hurewicz coordinate suffices: no natural choice of this isomorphism is needed.
private lemma proj_inj : Injective proj := by
  let e := torus.trans (circle.prodCongr circle).symm
  let u := (proj.comp e.symm.toAddMonoidHom).toIntLinearMap
  have : IsNoetherianRing ℤ := PrincipalIdealRing.isNoetherianRing
  have := (circle.prodCongr circle).toIntLinearEquiv.isNoetherian_iff.mpr
    (inferInstance : IsNoetherian ℤ (ℤ × ℤ))
  have sur : Surjective u := fun ⟨x, y⟩ ↦ ⟨e (push i₁ x + push i₂ y), by
    change proj (e.symm (e _)) = _; rw [e.symm_apply_apply, axes]⟩
  intro a b h; exact e.injective (IsNoetherian.injective_of_surjective_endomorphism u sur
    (show u (e a) = u (e b) by change proj (e.symm (e a)) = proj (e.symm (e b)); simpa using h))

private def plus : C(UnitAddCircle × UnitAddCircle, UnitAddCircle) :=
  ⟨fun z ↦ z.1 + z.2, continuous_add⟩
private lemma push_plus (a : IntegralHomology 1 (UnitAddCircle × UnitAddCircle)) :
    push plus a = (proj a).1 + (proj a).2 := by
  have split := proj_inj (axes (proj a).1 (proj a).2)
  conv_lhs => rw [← split]
  rw [map_add, ← push_comp, ← push_comp]
  have l : plus.comp i₁ = .id UnitAddCircle := by ext; simp [plus, i₁]
  have r : plus.comp i₂ = .id UnitAddCircle := by ext; simp [plus, i₂]
  rw [l, r, push_id, push_id]

private def power (n : ℕ) : C(UnitAddCircle, UnitAddCircle) := ⟨fun x ↦ n • x, by fun_prop⟩
private lemma power_read (n : ℕ) (x : IntegralHomology 1 UnitAddCircle) :
    push (power n) x = n • x := by
  induction n with
  | zero => rw [show power 0 = ContinuousMap.const UnitAddCircle 0 by ext; simp [power],
      push_const, zero_smul]
  | succ n ih =>
    let f := (power n).prodMk (ContinuousMap.id UnitAddCircle)
    have eq : power (n + 1) = plus.comp f := by ext; simp [power, plus, f, succ_nsmul]
    rw [eq, push_comp, push_plus]
    change push ContinuousMap.fst (push f x) + push ContinuousMap.snd (push f x) = _
    rw [← push_comp, ← push_comp]
    exact (congrArg₂ (· + ·) ih (push_id x)).trans (succ_nsmul x n).symm

private def rim : C(UnitAddCircle, ({0}ᶜ : Set ℂ)) :=
  ⟨fun t ↦ ⟨(AddCircle.toCircle t : ℂ), (AddCircle.toCircle t).coe_ne_zero⟩,
    (continuous_subtype_val.comp AddCircle.continuous_toCircle).subtype_mk _⟩

private def angle : C(({0}ᶜ : Set ℂ), UnitAddCircle) :=
  ⟨fun z ↦ (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
      ((homeomorphUnitSphereProd ℂ z).1),
    (AddCircle.homeomorphCircle _).symm.continuous.comp (homeomorphUnitSphereProd ℂ).continuous.fst⟩

private def radial : (rim.comp angle).Homotopy (ContinuousMap.id _) := by
  let e := homeomorphUnitSphereProd ℂ
  let u (w : I × ({0}ᶜ : Set ℂ)) : Ioi (0 : ℝ) :=
    ⟨(1 - (w.1 : ℝ)) + w.1 * (e w.2).2.val, by
      have h := (e w.2).2.property.out
      by_cases ht : (w.1 : ℝ) = 0
      · simp [ht]
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr w.1.property.2)
          (mul_pos (lt_of_le_of_ne w.1.property.1 (Ne.symm ht)) h)⟩
  have hu : Continuous u := Continuous.subtype_mk (by fun_prop) _
  refine ⟨⟨fun w ↦ e.symm ((e w.2).1, u w),
    e.symm.continuous.comp ((e.continuous.comp continuous_snd).fst.prodMk hu)⟩, ?_, ?_⟩
  · intro z; apply Subtype.ext
    change (u (0, z)).val • ((e z).1 : ℂ) = (AddCircle.toCircle (angle z) : ℂ)
    have h : AddCircle.toCircle (angle z) = (e z).1 := by
      rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
      exact (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).apply_symm_apply _
    simp [u, h]
  · intro z; apply e.injective; rw [e.apply_symm_apply]; refine Prod.ext ?_ ?_
    · rfl
    · apply Subtype.ext; simp [u]

private def nonzeroPower (n : ℕ) : C(({0}ᶜ : Set ℂ), ({0}ᶜ : Set ℂ)) :=
  ⟨fun z ↦ ⟨z.val ^ n, pow_ne_zero _ z.2⟩, (continuous_subtype_val.pow n).subtype_mk _⟩

private lemma punctured_power (n : ℕ) (x : IntegralHomology 1 ({0}ᶜ : Set ℂ)) :
    push (nonzeroPower n) x = n • x := by
  have ha : push rim (push angle x) = x := by
    rw [← push_comp]; exact (ConcreteCategory.congr_hom
      (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
        (f := TopCat.ofHom (rim.comp angle)) (g := 𝟙 (TopCat.of (({0}ᶜ : Set ℂ))))
        radial (AddCommGrpCat.of ℤ) 1) x).trans
      (push_id x)
  have eq : (nonzeroPower n).comp rim = rim.comp (power n) := by
    ext1 a; apply Subtype.ext; exact (congrArg (fun z : Circle ↦ (z : ℂ))
      (AddCircle.toCircle_nsmul a n)).symm
  calc push (nonzeroPower n) x = push ((nonzeroPower n).comp rim) (push angle x) := by
          rw [push_comp, ha]
    _ = n • x := by rw [eq, push_comp, power_read, map_nsmul, ha]

private def originPower (n : ℕ) := TopPair.ofHom (TopCat.ofHom (⟨fun z : ℂ ↦ z ^ n,
    continuous_id.pow n⟩ : C(ℂ, ℂ))) (TopCat.ofHom (nonzeroPower n))
    (X := TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ))
    (Y := TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)) (by ext; rfl)

private lemma boundary_mono : Mono ((relativeSingularBoundary _ (AddCommGrpCat.of ℤ) 1).app
    (TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ))) := by
  let P := TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)
  have : ContractibleSpace P.fst := inferInstanceAs (ContractibleSpace ℂ)
  apply ShortComplex.ShortExact.mono_δ
  exact isZero_singularHomology_of_contractible _ _ 2 (by decide) P.fst

private lemma local_power (k : ℕ) (x : localSingularHomology (AddCommGrpCat.of ℤ) 2
    (TopCat.of ℂ) 0) :
    ((relativeSingularHomologyFunctor _ (AddCommGrpCat.of ℤ) 2).map (originPower k)) x = k • x := by
  let P := TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)
  let δ := (relativeSingularBoundary _ (AddCommGrpCat.of ℤ) 1).app P
  have mo : Mono δ := boundary_mono
  apply (AddCommGrpCat.mono_iff_injective δ).mp mo
  rw [map_nsmul]; exact (ConcreteCategory.congr_hom
    ((relativeSingularBoundary _ (AddCommGrpCat.of ℤ) 1).naturality (originPower k)) x).trans
    (punctured_power k (δ x))

private lemma unit_homotopy {D : Type} [TopologicalSpace D] [ContractibleSpace D]
    (v : C(D, ({0}ᶜ : Set ℂ))) : v.Homotopic (.const _ ⟨1, one_ne_zero⟩) := by
  obtain ⟨c, hc⟩ := (id_nullhomotopic D).comp_right v
  have : PathConnectedSpace (({0}ᶜ : Set ℂ)) :=
    (unitsHomeomorphNeZero (G₀ := ℂ)).pathConnectedSpace
  let γ := PathConnectedSpace.somePath c ⟨1, one_ne_zero⟩
  exact hc.trans ⟨{ toFun := fun z ↦ γ z.1
                    continuous_toFun := γ.continuous.comp continuous_fst
                    map_zero_left := fun _ ↦ γ.source
                    map_one_left := fun _ ↦ γ.target }⟩

/-- **A nonvanishing factor on a contractible neighborhood does not change local power degree.**
Suppose on a contractible neighborhood a complex map has the form $j^k v$, with $j$
nonzero away from a marked point and $v$ everywhere nonzero. The induced map on integral
second homology relative to the puncture is $k$ times the map induced by $j$. When $j$
is an open coordinate, excision identifies this with the local degree calculation.

Source: Derived for the multiplicity assertion posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 8, p. 155. -/
public theorem power_factor {D : Type} [TopologicalSpace D] [ContractibleSpace D]
    (a : D) (J G : TopPair.ofSubset (X := TopCat.of D) ({a}ᶜ : Set D) ⟶
      TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ))
    (k : ℕ) (v : C(D, ℂ)) (hv : ∀ z, v z ≠ 0)
    (hg : ∀ z : ({a}ᶜ : Set D), (TopPair.Hom.snd G z).val =
      ((TopPair.Hom.snd J z).val : ℂ) ^ k * v z.val)
    (x : localSingularHomology (AddCommGrpCat.of ℤ) 2 (TopCat.of D) a) :
    let F := relativeSingularHomologyFunctor _ (AddCommGrpCat.of ℤ) 2
    F.map G x = k • F.map J x := by
  intro F
  let P := TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)
  let δ := (relativeSingularBoundary _ (AddCommGrpCat.of ℤ) 1).app P
  have : Mono δ := boundary_mono
  let H := (unit_homotopy (⟨fun z ↦ ⟨v z, hv z⟩, v.continuous.subtype_mk _⟩ :
    C(D, ({0}ᶜ : Set ℂ)))).some
  have HH : TopCat.Homotopy (TopPair.Hom.snd G) (TopPair.Hom.snd (J ≫ originPower k)) :=
    { toFun := fun w ↦ ⟨(TopPair.Hom.snd J w.2).val ^ k * (H (w.1, w.2.val)).val,
        mul_ne_zero (pow_ne_zero k (TopPair.Hom.snd J w.2).2) (H _).2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z ↦ Subtype.ext (by rw [H.apply_zero]; exact (hg z).symm)
      map_one_left := fun z ↦ Subtype.ext (by rw [H.apply_one]; exact mul_one _) }
  have eq : F.map G = F.map (J ≫ originPower k) := by
    apply (cancel_mono δ).mp
    rw [show F.map G ≫ δ = _ from (relativeSingularBoundary _ (AddCommGrpCat.of ℤ) 1).naturality G,
      show F.map (J ≫ originPower k) ≫ δ = _ from
        (relativeSingularBoundary _ (AddCommGrpCat.of ℤ) 1).naturality (J ≫ originPower k)]
    exact congrArg (_ ≫ ·) (HH.congr_homologyMap_singularChainComplexFunctor (AddCommGrpCat.of ℤ) 1)
  change F.map G x = k • F.map J x
  rw [eq, F.map_comp]; exact local_power k (F.map J x)

end ComplexPlaneDegree
end
