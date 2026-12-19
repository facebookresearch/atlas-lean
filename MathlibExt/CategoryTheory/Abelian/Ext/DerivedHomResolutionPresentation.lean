/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedHomComparisonRepresentatives
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Resolution-cycle presentations of a represented derived functor

Let `G : C ⥤ AddCommGrpCat.{w}` have an ordinary natural additive representation
`Hom(Z,-) ≃+ G`. In positive degree, a cycle in the actual mapped injective
resolution determines a unique closed resolution morphism with source `Z`. Its native
`extMk` class gives a surjective additive map from these cycles to Ext.

The kernel consists exactly of the actual incoming section boundaries. The
resulting quotient isomorphism therefore retains the original resolution
representatives. Composing it with the derived Hom comparison recovers the
native derived class of each cycle. No Ext-to-derived isomorphism or equality
of comparison families is supplied as a premise.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
  [EnoughInjectives C] [HasExt.{w} C]
  (Z : C) (G : C ⥤ AddCommGrpCat.{w}) [G.Additive]
  (a : ∀ Y : C, (Z ⟶ Y) ≃+ G.obj Y)
  (ha : ∀ {Y Y' : C} (g : Y ⟶ Y') (f : Z ⟶ Y),
    a Y' (f ≫ g) = G.map g (a Y f))

/-- The original three-term section complex in positive resolution degree. -/
abbrev resolvedPositiveShort (Q : C) (n : ℕ) : ShortComplex AddCommGrpCat.{w} :=
  (((G.mapHomologicalComplex (.up ℕ)).obj
    (injectiveResolution Q).cocomplex).sc' n (n + 1) (n + 2))

/-- Actual section cycles, with their original outgoing differential. -/
abbrev resolvedPositiveCycles (Q : C) (n : ℕ) :=
  (resolvedPositiveShort G Q n).g.hom.ker

/-- The ordinary Hom representation recovers the resolution map of a section cycle. -/
def resolvedPositiveHomRepresentative (Q : C) (n : ℕ)
    (z : resolvedPositiveCycles G Q n) :
    Z ⟶ (injectiveResolution Q).cocomplex.X (n + 1) :=
  (a ((injectiveResolution Q).cocomplex.X (n + 1))).symm z.val

/-- The recovered representative is closed under the original resolution differential. -/
theorem resolvedPositiveHomRepresentative_closed (Q : C) (n : ℕ)
    (z : resolvedPositiveCycles G Q n) :
    resolvedPositiveHomRepresentative Z G a Q n z ≫
      (injectiveResolution Q).cocomplex.d (n + 1) (n + 2) = 0 := by
  apply (a ((injectiveResolution Q).cocomplex.X (n + 2))).injective
  rw [ha, (a ((injectiveResolution Q).cocomplex.X (n + 2))).map_zero]
  rw [resolvedPositiveHomRepresentative,
    (a ((injectiveResolution Q).cocomplex.X (n + 1))).apply_symm_apply]
  exact z.property

/-- The actual section cycle is recovered after applying its ordinary Hom representation. -/
@[simp]
theorem resolvedPositiveHomRepresentative_value (Q : C) (n : ℕ)
    (z : resolvedPositiveCycles G Q n) :
    a ((injectiveResolution Q).cocomplex.X (n + 1))
      (resolvedPositiveHomRepresentative Z G a Q n z) = z.val :=
  (a ((injectiveResolution Q).cocomplex.X (n + 1))).apply_symm_apply z.val

/-- The canonical positive-cycle projection is defined by the native resolution Ext class. -/
def resolvedPositiveExtCycleMap (Q : C) (n : ℕ) :
    resolvedPositiveCycles G Q n →+ Ext.{w} Z Q (n + 1) where
  toFun z := (injectiveResolution Q).extMk
    (resolvedPositiveHomRepresentative Z G a Q n z) (n + 2) rfl
    (resolvedPositiveHomRepresentative_closed Z G a ha Q n z)
  map_zero' := by
    have hzero : resolvedPositiveHomRepresentative Z G a Q n 0 = 0 :=
      (a ((injectiveResolution Q).cocomplex.X (n + 1))).symm.map_zero
    simpa only [hzero] using (injectiveResolution Q).extMk_zero (n + 2) rfl
  map_add' z z' := by
    have hadd : resolvedPositiveHomRepresentative Z G a Q n (z + z') =
        resolvedPositiveHomRepresentative Z G a Q n z +
          resolvedPositiveHomRepresentative Z G a Q n z' :=
      (a ((injectiveResolution Q).cocomplex.X (n + 1))).symm.map_add z.val z'.val
    simpa only [hadd] using ((injectiveResolution Q).add_extMk
      (resolvedPositiveHomRepresentative Z G a Q n z)
      (resolvedPositiveHomRepresentative Z G a Q n z') (n + 2) rfl
      (resolvedPositiveHomRepresentative_closed Z G a ha Q n z)
      (resolvedPositiveHomRepresentative_closed Z G a ha Q n z')).symm

/-- Every projection value is the native Ext class of its actual closed resolution map. -/
@[simp]
theorem resolvedPositiveExtCycleMap_apply (Q : C) (n : ℕ)
    (z : resolvedPositiveCycles G Q n) :
    resolvedPositiveExtCycleMap Z G a ha Q n z =
      (injectiveResolution Q).extMk
        (resolvedPositiveHomRepresentative Z G a Q n z) (n + 2) rfl
        (resolvedPositiveHomRepresentative_closed Z G a ha Q n z) := rfl

/-- Native resolution representatives make the cycle projection surjective. -/
theorem resolvedPositiveExtCycleMap_surjective (Q : C) (n : ℕ) :
    Function.Surjective (resolvedPositiveExtCycleMap Z G a ha Q n) := by
  intro x
  obtain ⟨f, hf, hx⟩ := (injectiveResolution Q).extMk_surjective x (n + 2) rfl
  let z : resolvedPositiveCycles G Q n :=
    ⟨a ((injectiveResolution Q).cocomplex.X (n + 1)) f, by
      change G.map ((injectiveResolution Q).cocomplex.d (n + 1) (n + 2))
        (a ((injectiveResolution Q).cocomplex.X (n + 1)) f) = 0
      rw [← ha, hf, map_zero]⟩
  have hz : resolvedPositiveHomRepresentative Z G a Q n z = f :=
    (a ((injectiveResolution Q).cocomplex.X (n + 1))).symm_apply_apply f
  refine ⟨z, ?_⟩
  simpa only [resolvedPositiveExtCycleMap_apply, hz] using hx

/-- Vanishing is precisely the actual incoming section-boundary equation. -/
theorem resolvedPositiveExtCycleMap_eq_zero_iff (Q : C) (n : ℕ)
    (z : resolvedPositiveCycles G Q n) :
    resolvedPositiveExtCycleMap Z G a ha Q n z = 0 ↔
      ∃ t : G.obj ((injectiveResolution Q).cocomplex.X n),
        G.map ((injectiveResolution Q).cocomplex.d n (n + 1)) t = z.val := by
  rw [resolvedPositiveExtCycleMap_apply,
    (injectiveResolution Q).extMk_eq_zero_iff _ (n + 2) rfl _ n rfl]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨a ((injectiveResolution Q).cocomplex.X n) f, ?_⟩
    rw [← ha, hf, resolvedPositiveHomRepresentative_value]
  · rintro ⟨t, ht⟩
    refine ⟨(a ((injectiveResolution Q).cocomplex.X n)).symm t, ?_⟩
    apply (a ((injectiveResolution Q).cocomplex.X (n + 1))).injective
    rw [ha, (a ((injectiveResolution Q).cocomplex.X n)).apply_symm_apply,
      ht, resolvedPositiveHomRepresentative_value]

/-- The original positive representative formula is preserved by the derived comparison. -/
theorem derivedHomAddEquivOfHomEquiv_cycle_projection (Q : C) (n : ℕ)
    (z : resolvedPositiveCycles G Q n) :
    derivedHomAddEquivOfHomEquiv Z G a ha Q (n + 1)
      (resolvedPositiveExtCycleMap Z G a ha Q n z) =
        resolvedPositiveCycleClass G Q n z :=
  derivedHomAddEquivOfHomEquiv_extMk Z G a ha Q n
    (resolvedPositiveHomRepresentative Z G a Q n z)
    (resolvedPositiveHomRepresentative_closed Z G a ha Q n z) z
    (resolvedPositiveHomRepresentative_value Z G a Q n z).symm

/-- A cycle has zero native derived class exactly when it is an actual section boundary. -/
theorem resolvedPositiveCycleClass_eq_zero_iff (Q : C) (n : ℕ)
    (z : resolvedPositiveCycles G Q n) :
    resolvedPositiveCycleClass G Q n z = 0 ↔
      ∃ t : G.obj ((injectiveResolution Q).cocomplex.X n),
        G.map ((injectiveResolution Q).cocomplex.d n (n + 1)) t = z.val := by
  rw [← derivedHomAddEquivOfHomEquiv_cycle_projection Z G a ha Q n z,
    (derivedHomAddEquivOfHomEquiv Z G a ha Q (n + 1)).map_eq_zero_iff]
  exact resolvedPositiveExtCycleMap_eq_zero_iff Z G a ha Q n z

/-- Every native positive derived class has an actual section-cycle representative. -/
theorem resolvedPositiveCycleClass_surjective (Q : C) (n : ℕ) :
    Function.Surjective (resolvedPositiveCycleClass G Q n) := by
  intro x
  obtain ⟨y, hy⟩ := (derivedHomAddEquivOfHomEquiv Z G a ha Q (n + 1)).surjective x
  obtain ⟨z, rfl⟩ := resolvedPositiveExtCycleMap_surjective Z G a ha Q n y
  exact ⟨z, (derivedHomAddEquivOfHomEquiv_cycle_projection Z G a ha Q n z).symm.trans hy⟩

/-- Ext is the quotient of actual section cycles by their actual projection kernel. -/
def resolvedPositiveExtQuotientEquiv (Q : C) (n : ℕ) :
    resolvedPositiveCycles G Q n ⧸ (resolvedPositiveExtCycleMap Z G a ha Q n).ker ≃+
      Ext.{w} Z Q (n + 1) :=
  QuotientAddGroup.quotientKerEquivOfSurjective
    (resolvedPositiveExtCycleMap Z G a ha Q n)
    (resolvedPositiveExtCycleMap_surjective Z G a ha Q n)

/-- The quotient-to-Ext map retains the original resolution-cycle projection. -/
@[simp]
theorem resolvedPositiveExtQuotientEquiv_mk (Q : C) (n : ℕ)
    (z : resolvedPositiveCycles G Q n) :
    resolvedPositiveExtQuotientEquiv Z G a ha Q n (QuotientAddGroup.mk z) =
      resolvedPositiveExtCycleMap Z G a ha Q n z := rfl

/-- The same actual cycle quotient gives the positive derived group. -/
def resolvedPositiveDerivedQuotientEquiv (Q : C) (n : ℕ) :
    resolvedPositiveCycles G Q n ⧸ (resolvedPositiveExtCycleMap Z G a ha Q n).ker ≃+
      (G.rightDerived (n + 1)).obj Q :=
  (resolvedPositiveExtQuotientEquiv Z G a ha Q n).trans
    (derivedHomAddEquivOfHomEquiv Z G a ha Q (n + 1))

/-- Its actual quotient class is the original native derived resolution-cycle class. -/
@[simp]
theorem resolvedPositiveDerivedQuotientEquiv_mk (Q : C) (n : ℕ)
    (z : resolvedPositiveCycles G Q n) :
    resolvedPositiveDerivedQuotientEquiv Z G a ha Q n (QuotientAddGroup.mk z) =
      resolvedPositiveCycleClass G Q n z :=
  derivedHomAddEquivOfHomEquiv_cycle_projection Z G a ha Q n z

/-- Values on the original surjective cycle presentation determine a comparison uniquely. -/
theorem derivedHomAddEquivOfHomEquiv_unique (Q : C) (n : ℕ)
    (e : Ext.{w} Z Q (n + 1) → (G.rightDerived (n + 1)).obj Q)
    (he : ∀ z : resolvedPositiveCycles G Q n,
      e (resolvedPositiveExtCycleMap Z G a ha Q n z) = resolvedPositiveCycleClass G Q n z) :
    e = derivedHomAddEquivOfHomEquiv Z G a ha Q (n + 1) := by
  funext x
  obtain ⟨z, rfl⟩ := resolvedPositiveExtCycleMap_surjective Z G a ha Q n x
  exact (he z).trans (derivedHomAddEquivOfHomEquiv_cycle_projection Z G a ha Q n z).symm

end CategoryTheory.Abelian
