/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularCohomology.Basic
public import MathlibExt.CategoryTheory.Abelian.Ext.IntegralSize
import MathlibExt.Algebra.Module.PIDProjectiveSubmodule
import MathlibExt.Algebra.Homology.ShortComplex.CyclesImage
import MathlibExt.CategoryTheory.Abelian.Ext.ProjectivePresentation
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence

/-!
# Countability of adjacent cohomology groups

Integral singular chain groups are projective in every degree. The two cardinality comparisons
needed here use the cycles–image splitting and the presentation of homology by cycles modulo
boundaries. Neither comparison requires a natural splitting of the universal coefficient sequence.

Reference: A. Hatcher, *Algebraic Topology*, author's online edition
(https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §3.F, Proposition 3F.12, pp. 318–320.
-/

noncomputable section

universe w

open CategoryTheory Abelian AddCommGrpCat
open AlgebraicTopology CategoryTheory.Limits
open scoped Simplicial
namespace AlgebraicTopology.IntegralCohomologySize

private abbrev Z := of ℤ

private lemma proj_source {P Q : AddCommGrpCat.{0}} (f : P ⟶ Q) [Mono f] [Projective Q] :
    Projective P := by
  let F := forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
  let _ : Projective (ModuleCat.of ℤ Q) := (F.asEquivalence.map_projective_iff _).mp
    (inferInstanceAs (Projective Q))
  let L := f.hom.toIntLinearMap
  let _ : Module.Projective ℤ Q := (ModuleCat.of ℤ Q).projective_of_module_projective
  let _ : Module.Projective ℤ L.range := Module.Projective.submodule_of_isPrincipalIdealRing L.range
  let _ : Module.Projective ℤ P := Module.Projective.of_equiv'
    (LinearEquiv.ofInjective L ((AddCommGrpCat.mono_iff_injective f).mp inferInstance)).symm
  exact (F.asEquivalence.map_projective_iff (ModuleCat.of ℤ P)).mpr inferInstance

private abbrev chains (X : TopCat.{0}) := singularIntegralChainFunctor.obj X

private abbrev cochains (X : TopCat.{0}) := (singularCochainComplexFunctor Z).obj (Opposite.op X)

private abbrev cohom (X : TopCat.{0}) (n : ℕ) := (singularCohomologyFunctor Z n).obj (Opposite.op X)

private abbrev prev (n : ℕ) := (ComplexShape.up ℕ).prev n

private abbrev S (X : TopCat.{0}) (n : ℕ) := (chains X).sc' (n + 1) n (prev n)

private lemma proj_term (X : TopCat.{0}) (n : ℕ) : Projective ((chains X).X n) :=
  inferInstanceAs
    (Projective (∐ fun _ : (TopCat.toSSet.obj X) _⦋n⦌ ↦ singularIntegralCoefficients.{0}))

private def cls (X : TopCat.{0}) {n : ℕ} (f : (chains X).X n ⟶ Z)
    (hf : (chains X).d (n + 1) n ≫ f = 0) : cohom X n := by
  let T := (cochains X).sc n
  have h : f ∈ T.g.hom.ker := by
    change (chains X).d ((ComplexShape.up ℕ).next n) n ≫ f = 0
    rw [CochainComplex.next]; exact hf
  exact (singularCohomologyQuotientIso Z X n).inv
    (QuotientAddGroup.mk (s := T.abToCycles.range) ⟨f, h⟩)

private lemma of_eq_cls (X : TopCat.{0}) {n : ℕ} {f g : (chains X).X n ⟶ Z} {hf hg}
    (h : cls X f hf = cls X g hg) :
    ∃ u : (chains X).X (prev n) ⟶ Z, (chains X).d n (prev n) ≫ u = f - g := by
  let T := (cochains X).sc n
  let e := singularCohomologyQuotientIso Z X n
  change e.inv _ = e.inv _ at h
  have hh := (ConcreteCategory.bijective_of_isIso e.inv).injective h
  obtain ⟨x, hx⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hh
  exact ⟨x, congrArg Subtype.val hx⟩
-- Lift a functional on homology to a cocycle. If the lifts differ by a coboundary,
-- restriction to cycles kills that difference and surjectivity onto homology recovers equality.

private lemma count_dual (X : TopCat.{0}) (n : ℕ) [Countable (cohom X n)] :
    Countable ((S X n).homology ⟶ Z) := by
  let s := S X n
  let _ : Projective s.X₃ := proj_term X _
  let _ : Projective (Abelian.image s.g) := proj_source (Abelian.image.ι s.g)
  let r : s.X₂ ⟶ s.cycles := s.cyclesImageSESSplitting.r
  have hr : s.iCycles ≫ r = 𝟙 _ := (s.cyclesImageSESSplitting).f_r
  have fac : s.f ≫ r = s.toCycles := by rw [← s.toCycles_i, Category.assoc, hr, Category.comp_id]
  let lift (a : s.homology ⟶ Z) := r ≫ s.homologyπ ≫ a
  have closed (a : s.homology ⟶ Z) : s.f ≫ lift a = 0 := by
    change _ ≫ r ≫ _ ≫ _ = _
    rw [← Category.assoc, fac, ← Category.assoc, s.toCycles_comp_homologyπ, zero_comp]
  apply Function.Injective.countable
    (f := fun a : s.homology ⟶ Z ↦ cls X (n := n) (lift a) (closed a))
  intro a b eq; obtain ⟨u, hu⟩ := of_eq_cls X eq
  apply (cancel_epi s.homologyπ).mp; apply sub_eq_zero.mp
  have hz : s.iCycles ≫ (lift a - lift b) = 0 := by
    change s.g ≫ u = lift a - lift b at hu
    rw [← hu]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u) s.iCycles_g).trans zero_comp)
  simpa only [lift, Preadditive.comp_sub, ← Category.assoc, hr, Category.id_comp] using hz
variable [HasExt.{w} AddCommGrpCat.{0}]

private def boundaryHom (X : TopCat.{0}) (n : ℕ) :
    (Abelian.image (S X n).f ⟶ Z) →+ Ext.{w} (S X n).homology Z 1 :=
  ((S X n).imageCyclesHomologySES_shortExact.extClass.precomp Z (by decide : 1 + 0 = 1)).comp
    Ext.addEquiv₀.symm.toAddMonoidHom
-- Represent Ext by maps from boundaries into the integers. Equal cohomology classes
-- mean that the difference extends to the chain group, hence in particular to cycles.

private lemma count_ext (X : TopCat.{0}) (n : ℕ) [Countable (cohom X (n + 1))] :
    Countable (Ext.{w} (S X n).homology Z 1) := by
  let s := S X n
  let _ : Projective s.X₂ := proj_term X n
  let _ : Projective s.cycles := proj_source s.iCycles
  let J := s.imageCyclesHomologySES
  let hJ := s.imageCyclesHomologySES_shortExact
  let c := boundaryHom.{w} X n
  let _ : Projective J.X₂ := inferInstanceAs (Projective s.cycles)
  have onto : Function.Surjective c :=
    ((AddCommGrpCat.epi_iff_surjective _).mp (hJ.extPresentationSequence_epi Z)).comp
      Ext.addEquiv₀.symm.surjective
  choose rep hr using onto
  let d := Abelian.factorThruImage s.f
  have d0 : (chains X).d ((n + 1) + 1) (n + 1) ≫ d = 0 := by
    apply (cancel_mono (Abelian.image.ι s.f)).mp
    rw [Category.assoc, Abelian.image.fac, zero_comp]; exact (chains X).d_comp_d ..
  let v (e : Ext.{w} s.homology Z 1) := d ≫ rep e
  have closed (e : Ext.{w} s.homology Z 1) : (chains X).d ((n + 1) + 1) (n + 1) ≫ v e = 0 := by
    change _ ≫ d ≫ _ = _; rw [← Category.assoc, d0, zero_comp]
  apply Function.Injective.countable
    (f := fun e : Ext.{w} s.homology Z 1 ↦ cls X (n := n + 1) (v e) (closed e))
  intro a b eq; obtain ⟨u, hu⟩ := of_eq_cls X eq
  revert u; rw [show prev (n + 1) = n by simp [prev]]; intro u hu
  have he : rep a - rep b = Abelian.image.ι s.f ≫ u := by
    apply (cancel_epi d).mp
    rw [Preadditive.comp_sub, ← Category.assoc, Abelian.image.fac]; exact hu.symm
  have hf : rep a - rep b = J.f ≫ s.iCycles ≫ u := he.trans
    (((congrArg (· ≫ u) s.boundaryCyclesMap_i).symm).trans (Category.assoc _ _ _))
  apply sub_eq_zero.mp; rw [← hr a, ← hr b, ← map_sub, hf]
  exact (hJ.extClass_comp_mk₀_eq_zero_iff _).mpr ⟨s.iCycles ≫ u, rfl⟩
omit [HasExt.{w} AddCommGrpCat.{0}] in
/-- **Countable cohomology in adjacent degrees forces finitely generated homology.**
Let $X$ be any space. If the ordinary integral cohomology groups in degrees $n$ and $n + 1$
are both countable, then $H_n(X; \mathbb Z)$ is finitely generated. Equivalently, if that
homology group is not finitely generated, at least one of the two cohomology groups is
uncountable. No connectedness, CW or finite-type hypothesis is imposed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=327),
author's online edition, §3.F, Proposition 3F.12, pp. 318–320, for this integral homology
and cohomology assertion. -/
public theorem finite_homology_of_adjacent_countable (X : TopCat.{0}) (n : ℕ)
    [Countable ((singularCohomologyFunctor (of ℤ) n).obj (Opposite.op X))]
    [Countable ((singularCohomologyFunctor (of ℤ) (n + 1)).obj (Opposite.op X))] :
    Module.Finite ℤ (singularIntegralHomology n X) := by
  let _ := count_dual X n
  let _ : Countable ((S X n).homology →+ ℤ) :=
    (homAddEquiv (M := (S X n).homology) (N := Z)).symm.injective.countable
  let _ : HasExt.{1} AddCommGrpCat.{0} := HasExt.standard AddCommGrpCat.{0}
  let _ := count_ext.{1} X n
  let _ : Module.Finite ℤ (S X n).homology :=
    (IntegralSize.finite_iff_countable.{1} (S X n).homology).mpr ⟨inferInstance, inferInstance⟩
  let e := (chains X).homologyIsoSc' (n + 1) n (prev n) (by simp) (by cases n <;> simp [prev])
  exact Module.Finite.of_surjective e.inv.hom.toIntLinearMap
    (ConcreteCategory.bijective_of_isIso e.inv).surjective

omit [HasExt.{w} AddCommGrpCat.{0}] in
/-- **Infinite integral homology torsion forces uncountability in the next degree.**
For any space, if $H^{n + 1}(X; \mathbb Z)$ is countable then the torsion subgroup of
$H_n(X; \mathbb Z)$ is finite. This needs no countability assumption in degree $n$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=327),
author's online edition, §3.F, Proposition 3F.12, pp. 318–320, for the adjacent-degree
obstruction; this sharper torsion-only conclusion is derived here. -/
public theorem finite_torsion_of_succ_countable (X : TopCat.{0}) (n : ℕ)
    [Countable ((singularCohomologyFunctor (of ℤ) (n + 1)).obj (Opposite.op X))] :
    Finite (AddCommGroup.torsion (singularIntegralHomology n X)) := by
  let _ : HasExt.{1} AddCommGrpCat.{0} := HasExt.standard AddCommGrpCat.{0}
  let _ := count_ext.{1} X n
  have : Finite (AddCommGroup.torsion (S X n).homology) := IntegralSize.finite_torsion.{1}
  let e := (chains X).homologyIsoSc' (n + 1) n (prev n) (by simp) (by cases n <;> simp [prev])
  let f (x : AddCommGroup.torsion (singularIntegralHomology n X)) :
      AddCommGroup.torsion (S X n).homology :=
    ⟨e.hom.hom x.val, AddCommGroup.le_comap_torsion e.hom.hom x.property⟩
  exact Finite.of_injective f fun x y he ↦ Subtype.ext
    ((ConcreteCategory.bijective_of_isIso e.hom).injective (congrArg Subtype.val he))

end AlgebraicTopology.IntegralCohomologySize

end
