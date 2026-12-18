/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Tactic

/-!
# Connecting classes for integral extension defects
-/

public noncomputable section
open CategoryTheory CategoryTheory.Abelian
namespace AddCommGrpCat.IntegralDefects
universe w
local notation "D" => AddCircle (1 : ℚ)
variable {S : ShortComplex AddCommGrpCat.{0}} [HasExt.{w} AddCommGrpCat.{0}]

def boundary (h : S.ShortExact) (A : Type) [AddCommGroup A] :
    (A →+ S.X₃) →+ Ext.{w} (of A) S.X₁ 1 :=
  (h.extClass.postcomp (of A) rfl).comp
    ((homAddEquiv (M := of A) (N := S.X₃)).symm.trans Ext.addEquiv₀.symm).toAddMonoidHom

/-- **A pulled-back coefficient extension vanishes exactly when its character lifts.**
For a short exact coefficient sequence $0\to U\to V\to W\to0$ and $c:A\to W$, the first
extension class obtained by pulling back along $c$ is zero precisely when $c$ comes from
a homomorphism $A\to V$. This applies to both rational and finite cyclic coefficients.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Proposition 3F.11, printed p. 317, for the Hom–Ext exact
sequences; applied to the criteria posed in Exercise 9(a, b), printed pp. 320–321. -/
lemma boundary_zero (h : S.ShortExact) {A : Type} [AddCommGroup A] (c : A →+ S.X₃) :
    boundary h A c = 0 ↔ ∃ q : A →+ S.X₂, S.g.hom.comp q = c := by
  change (Ext.mk₀ (ofHom c)).comp h.extClass rfl = 0 ↔ _
  constructor
  · intro hc
    obtain ⟨v, hv⟩ := Ext.covariant_sequence_exact₃ (of A) h (Ext.mk₀ (ofHom c)) rfl hc
    obtain ⟨q, rfl⟩ := Ext.addEquiv₀.symm.surjective v
    exact ⟨q.hom, congrArg Hom.hom ((Ext.mk₀_bijective.{w} _ _).injective
      ((Ext.mk₀_comp_mk₀ q S.g).symm.trans hv))⟩
  · rintro ⟨q, rfl⟩
    change (Ext.mk₀ (ofHom q ≫ S.g)).comp h.extClass _ = 0
    rw [← Ext.mk₀_comp_mk₀_assoc, h.comp_extClass, Ext.comp_zero]

lemma boundary_range (h : S.ShortExact) {A : Type} [AddCommGroup A] (e : Ext (of A) S.X₁ 1) :
    e ∈ (boundary h A).range ↔ e.comp (Ext.mk₀ S.f) (add_zero 1) = 0 := by
  constructor
  · rintro ⟨c, rfl⟩
    change ((Ext.mk₀ (ofHom c)).comp h.extClass rfl).comp (Ext.mk₀ S.f) _ = 0
    rw [Ext.comp_assoc_of_third_deg_zero, h.extClass_comp, Ext.comp_zero]
  · intro he
    obtain ⟨v, hv⟩ := Ext.covariant_sequence_exact₁ (of A) h e he (by decide : 0 + 1 = 1)
    obtain ⟨q, rfl⟩ := Ext.addEquiv₀.symm.surjective v
    exact ⟨q.hom, hv⟩

abbrev rationalRow : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (ofHom (Int.castAddHom ℚ))
    (ofHom (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)))) (by
      apply ConcreteCategory.hom_ext; intro z
      change (↑((z : ℤ) : ℚ) : D) = 0
      exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨z, by simp⟩)

omit [HasExt.{w} AddCommGrpCat.{0}] in
lemma rational_exact : rationalRow.ShortExact where
  exact := ShortComplex.ab_exact_iff_range_eq_ker.mpr (by
    change (Int.castAddHom ℚ).range = (QuotientAddGroup.mk' _).ker
    rw [Int.range_castAddHom, QuotientAddGroup.ker_mk'])
  mono_f := (mono_iff_injective _).mpr (Int.cast_injective (α := ℚ))
  epi_g := (epi_iff_surjective _).mpr (QuotientAddGroup.mk'_surjective _)

lemma rational_onto (A : Type) [AddCommGroup A] : Function.Surjective (boundary rational_exact A) :=
  fun e => (boundary_range rational_exact e).mpr (Ext.eq_zero_of_injective (I := of ℚ) _)

end AddCommGrpCat.IntegralDefects
