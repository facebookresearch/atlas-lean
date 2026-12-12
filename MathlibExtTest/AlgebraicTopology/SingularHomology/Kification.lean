/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.Kification
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.Path

/-! # Compact generation can change a Hausdorff topology and even its homotopy type. -/

noncomputable section

open Set Topology CompactlyGenerated.Kification ContinuousMap CategoryTheory AlgebraicTopology
open scoped unitInterval Topology.Homotopy

namespace KificationTest

-- The Fortissimo space on a copy of the reals: every nonzero point is isolated, and
-- a neighborhood of the distinguished point omits at most countably many points.
private structure Cloud where
  label : ℝ

private def origin : Cloud := ⟨0⟩

private instance cloudTopology : TopologicalSpace Cloud where
  IsOpen U := origin ∈ U → Uᶜ.Countable
  isOpen_univ := by simp
  isOpen_inter U V hU hV hx := by rw [compl_inter]; exact (hU hx.1).union (hV hx.2)
  isOpen_sUnion S hS hx := by
    obtain ⟨U, hu, ho⟩ := hx
    exact (hS U hu ho).mono (compl_subset_compl.mpr (subset_sUnion_of_mem hu))

private lemma closed_countable {S : Set Cloud} (hS : S.Countable) : IsClosed S := by
  apply isOpen_compl_iff.mp; change origin ∈ Sᶜ → Sᶜᶜ.Countable; simpa using fun _ => hS

private lemma isolated {x : Cloud} (hx : origin ≠ x) : IsClopen ({x} : Set Cloud) :=
  ⟨closed_countable (countable_singleton _), fun ho => (hx ho).elim⟩

private instance separated : TotallySeparatedSpace Cloud := by
  apply totallySeparatedSpace_iff_exists_isClopen.mpr; intro x y ne
  by_cases hx : origin = x
  · exact ⟨{y}ᶜ, (isolated (hx ▸ ne)).compl, ne, fun h => h rfl⟩
  · exact ⟨{x}, isolated hx, rfl, Ne.symm ne⟩

private lemma origin_not_open : ¬ IsOpen ({origin} : Set Cloud) := by
  intro h
  have count : (univ : Set Cloud).Countable := by
    have := (countable_singleton origin).union (h rfl)
    simpa using this
  exact Cardinal.not_countable_real (by
    simpa using count.preimage (f := Cloud.mk) (fun _ _ e => congrArg Cloud.label e))

private lemma compact_finite {S : Set Cloud} (hS : IsCompact S) : S.Finite := by
  by_contra h
  have h' : (S \ {origin}).Infinite := Set.Infinite.sdiff h (finite_singleton _)
  obtain ⟨T, hT, ct, inf⟩ := h'.exists_subset_countable_infinite
  apply inf; apply (hS.of_isClosed_subset (closed_countable ct) (hT.trans sdiff_subset)).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr; intro x hx
  exact ⟨{x}, (isolated (fun e => (hT hx).2 e.symm)).isOpen, singleton_inter_of_mem hx⟩

private instance replacementDiscrete : DiscreteTopology (Space.{0} Cloud) := by
  apply discreteTopology_iff_forall_isOpen.mpr; intro U
  apply WithGeneratedByTopology.isOpen_iff.mpr; intro P f
  have := (compact_finite (isCompact_range f.continuous)).to_subtype
  let V : Set (range f) := {y | (points.{0} Cloud).symm y.val ∈ U}
  exact (isOpen_discrete V).preimage f.continuous.rangeFactorization

-- The comparison has no continuous right inverse even up to homotopy, despite
-- inducing isomorphisms of the singular complexes and all positive homotopy groups.
private lemma no_homotopy_section : ¬ ∃ s : C(Cloud, Space.{0} Cloud),
    ((compare.{0} Cloud).comp s).Homotopic (.id Cloud) := by
  rintro ⟨s, ⟨H⟩⟩
  have right (x : Cloud) : compare.{0} Cloud (s x) = x := by
    have eq := TotallyDisconnectedSpace.eq_of_continuous _ (H.evalAt x).continuous 0 1
    exact (H.apply_zero x).symm.trans (eq.trans (H.apply_one x))
  have inverse : Continuous (points.{0} Cloud).symm := by
    convert s.continuous using 1; funext x; apply (points.{0} Cloud).injective; exact (right x).symm
  exact origin_not_open ((isOpen_discrete ((points.{0} Cloud) ⁻¹' {origin})).preimage inverse)

example : IsIso (TopCat.toSSet.map (comparison.{0}.app (TopCat.of Cloud))) ∧
    (∀ n, Function.Bijective (HomotopyGroup.mapOfEq (N := Fin n) (compare.{0} Cloud)
      (x := (points.{0} Cloud).symm origin) rfl)) ∧
    ¬ ∃ s : C(Cloud, Space.{0} Cloud), ((compare.{0} Cloud).comp s).Homotopic (.id Cloud) :=
  ⟨isIso_singular_comparison _, fun n => bijective_homotopyMap (Fin n) _, no_homotopy_section⟩

-- In fact no other choice of map can give a homotopy equivalence either. A right
-- inverse up to homotopy is pointwise a genuine right inverse in this space.
example : ¬ Nonempty (Space.{0} Cloud ≃ₕ Cloud) := by
  rintro ⟨e⟩; obtain ⟨H⟩ := e.right_inv
  have right (x : Cloud) : e (e.symm x) = x := by
    have eq := TotallyDisconnectedSpace.eq_of_continuous _ (H.evalAt x).continuous 0 1
    exact (H.apply_zero x).symm.trans (eq.trans (H.apply_one x))
  have inj : Function.Injective e.symm := Function.LeftInverse.injective right
  have pre := (isOpen_discrete ({e.symm origin} : Set (Space.{0} Cloud))).preimage e.symm.continuous
  have eq : e.symm ⁻¹' {e.symm origin} = {origin} := Set.ext fun _ => inj.eq_iff
  exact origin_not_open (eq ▸ pre)

-- A nonconstant edge in a product with the Fortissimo space. Lift its actual
-- parametrization, not a homologous chain. Its oriented boundary runs from 2 to 5.
private abbrev Y := TopCat.of (ℝ × Cloud)
private def edgeMap : TopCat.I.{0} ⟶ Y :=
  TopCat.ofHom ⟨fun t => (2 + 3 * (t.down : ℝ), origin), by fun_prop⟩

open scoped Simplicial in
example : let edge := TopCat.toSSetObj₁Equiv.symm edgeMap
    let K := replacement.{0}.obj Y
    let T := TopCat.toSSet.obj K
    let S := TopCat.toSSet.obj Y
    let R := AddCommGrpCat.of ℤ
    ∃ lifted : T _⦋1⦌, (singularIso.{0}.hom.app Y).app _ lifted = edge ∧
      T.ιChainComplex lifted ≫ ((singularChainsIso.{0} AddCommGrpCat R).hom.app Y).f 1 ≫
        (S.chainComplex R).d 1 0 =
          S.ιChainComplex (TopCat.toSSetObj₀Equiv.symm ((5, origin) : ℝ × Cloud)) -
          S.ιChainComplex (TopCat.toSSetObj₀Equiv.symm ((2, origin) : ℝ × Cloud)) := by
  intro edge K T S R
  let e := (singularIso.{0}.app Y).app (Opposite.op ⦋1⦌)
  let lifted := e.toEquiv.symm edge
  have hlifted : (singularIso.{0}.hom.app Y).app _ lifted = edge := e.toEquiv.apply_symm_apply edge
  refine ⟨lifted, hlifted, ?_⟩
  rw [singularChainsIso_hom_app]; rw [singularIso_hom_app] at hlifted
  change T.ιChainComplex lifted ≫
    (SSet.chainComplexMap (TopCat.toSSet.map (comparison.{0}.app Y)) R).f 1 ≫ _ = _
  rw [SSet.ι_chainComplexMap_f_assoc, hlifted]
  change S.ιChainComplex edge ≫ (S.chainComplex R).d (0 + 1) 0 = _
  rw [SSet.ιChainComplex_d (X := S) (R := R) (n := 0) (x := edge)]
  change ∑ i : Fin 2, (-1 : ℤ) ^ i.val • S.ιChainComplex (R := R) (S.δ i edge) = _
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    ← sub_eq_add_neg]
  have stop : edgeMap 1 = ((5, origin) : ℝ × Cloud) := by
    refine Prod.ext ?_ rfl; change (2 : ℝ) + 3 * 1 = 5; norm_num
  have start : edgeMap 0 = ((2, origin) : ℝ × Cloud) := by
    refine Prod.ext ?_ rfl; change (2 : ℝ) + 3 * 0 = 2; ring
  simp only [S, edge, TopCat.δ_zero_toSSetObj₁Equiv.symm, TopCat.δ_one_toSSetObj₁Equiv.symm,
    stop, start]

-- Multiplication survives in degree one, with nontrivial integer winding, not just
-- equality of cardinalities. Obtain a lift of winding three and double it upstairs.
example : let x := (points.{0} (AddCircle (1 : ℝ))).symm 0
    let y := compare.{0} (AddCircle (1 : ℝ)) x
    let winding := (HomotopyGroup.pi1MulEquivFundamentalGroup (x := y)).trans
      (AddCircle.windingNumberIso y)
    ∃ a : HomotopyGroup (Fin 1) (Space.{0} (AddCircle (1 : ℝ))) x,
      (winding (HomotopyGroup.mapOfEq (x := x) (compare.{0} _) rfl (a * a))).toAdd = 6 := by
  intro x y winding
  let e := homotopyMulEquiv (Fin 1) x
  let a := e.symm (winding.symm (Multiplicative.ofAdd 3))
  refine ⟨a, ?_⟩
  rw [← homotopyMulEquiv_apply (Fin 1) x]; change (winding (e (a * a))).toAdd = 6
  rw [map_mul, map_mul]; simp [a]

-- Lifting a moving relative homotopy preserves all intermediate values. The
-- marked set is the origin, not the whole domain or just a constraint on endpoints.
example : let f : C(ℝ, ℝ × Cloud) := ⟨fun x => (x, origin), by fun_prop⟩
    let g : C(ℝ, ℝ × Cloud) := ⟨fun x => (-x, origin), by fun_prop⟩
    ∃ H : (liftProbe.{0} f).HomotopyRel (liftProbe.{0} g) {0},
      ∀ t x, compare.{0} _ (H (t, x)) = ((1 - 2 * (t : ℝ)) * x, origin) := by
  intro f g
  let h : C(I × ℝ, ℝ × Cloud) := ⟨fun z => ((1 - 2 * (z.1 : ℝ)) * z.2, origin), by fun_prop⟩
  let c := CompactlyGenerated.Kification.compare.{0} (ℝ × Cloud)
  let H : (c.comp (liftProbe.{0} f)).HomotopyRel (c.comp (liftProbe.{0} g)) {0} := by
    refine ⟨⟨h, ?_, ?_⟩, ?_⟩
    · intro x; change ((1 - 2 * (0 : ℝ)) * x, origin) = _; simp [f, c]
    · intro x; change ((1 - 2 * (1 : ℝ)) * x, origin) = _; simp [g, c]; ring
    · rintro t x (rfl : x = 0); change ((1 - 2 * (t : ℝ)) * 0, origin) = _; simp [f, c]
  exact ⟨(homotopyRelEquiv _ _ _).symm H, homotopyRelEquiv_symm_apply _ _ _ H⟩

-- The probe construction does not identify topologically indistinguishable points.
-- The lifted path has two distinct endpoints even when the original topology is indiscrete.
private structure Twin where
  bit : Bool

private instance twinTopology : TopologicalSpace Twin := ⊤
private instance twinIndiscrete : IndiscreteTopology Twin := ⟨rfl⟩

example : ∃ p : Path ((points.{0} Twin).symm ⟨false⟩) ((points.{0} Twin).symm ⟨true⟩),
    p 0 ≠ p 1 := by
  let γ : C(I, Twin) := ⟨fun t => ⟨decide (t = 1)⟩, continuous_of_indiscreteTopology⟩
  have h₀ : γ 0 = ⟨false⟩ := by simp [γ]
  have h₁ : γ 1 = ⟨true⟩ := by simp [γ]
  let p : Path ((points.{0} Twin).symm ⟨false⟩) ((points.{0} Twin).symm ⟨true⟩) :=
    ⟨liftProbe.{0} γ, (points.{0} Twin).injective ((compare_liftProbe γ 0).trans h₀),
      (points.{0} Twin).injective ((compare_liftProbe γ 1).trans h₁)⟩
  refine ⟨p, ?_⟩; rw [p.source, p.target]
  exact fun h => Bool.noConfusion (congrArg Twin.bit ((points.{0} Twin).symm.injective h))

example : Function.Bijective (TopCat.zerothHomotopyMap (comparison.{0}.app (TopCat.of Empty))) :=
  bijective_componentMap _

end KificationTest
