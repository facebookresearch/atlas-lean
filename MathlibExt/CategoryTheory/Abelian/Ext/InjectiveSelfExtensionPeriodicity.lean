/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveDimensionShift
public import MathlibExt.CategoryTheory.Abelian.Ext.SelfExtensionPowers

/-!
# Positive self-extension periodicity with injective middle term

An actual self-extension with injective middle term gives periodicity by
native right Yoneda composition. Its positive iterates are additive
equivalences in the contravariant source object. If the original projection
has no section, its native class and every positive power are nonzero.

This is the covariant counterpart of projective-middle periodicity; it uses
actual injective vanishing and no injective replacement functor.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- A zero native extension class gives a section of the original projection,
by the degree-zero native covariant Ext sequence. -/
theorem section_of_extClass_eq_zero {S : ShortComplex C} (hS : S.ShortExact)
    (he : hS.extClass = 0) : ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ := by
  have hx : (Ext.mk₀ (𝟙 S.X₃)).comp hS.extClass (zero_add 1) = 0 := by
    rw [he, Ext.comp_zero]
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ S.X₃ hS (Ext.mk₀ (𝟙 S.X₃))
    (zero_add 1) hx
  obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective S.X₃ S.X₂).surjective x
  refine ⟨s, (Ext.mk₀_bijective S.X₃ S.X₃).injective ?_⟩
  simpa only [Ext.mk₀_comp_mk₀] using hx

/-- Absence of a section of the actual projection makes the native class nonzero. -/
theorem extClass_ne_zero_of_no_section {S : ShortComplex C} (hS : S.ShortExact)
    (hn : ¬ ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃) : hS.extClass ≠ 0 :=
  fun he => hn (section_of_extClass_eq_zero hS he)

variable {X I : C} {i : X ⟶ I} {p : I ⟶ X} {hip : i ≫ p = 0}

/-- Injective-middle periodicity is the actual positive right Yoneda boundary. -/
abbrev injectiveSelfExtensionShift (hS : (ShortComplex.mk i p hip).ShortExact)
    [Injective I] (Y : C) (n : ℕ) : Ext Y X (n + 1) ≃+ Ext Y X (n + 2) :=
  covariantDimensionShiftEquiv hS Y n

/-- Positive right-composition periodicity iterates, built from native
covariant dimension shifts. -/
def injectiveSelfPeriodicityEquiv (hS : (ShortComplex.mk i p hip).ShortExact)
    [Injective I] (Y : C) (n : ℕ) :
    (m : ℕ) → Ext Y X (n + 1) ≃+ Ext Y X (n + m + 1)
  | 0 => AddEquiv.refl _
  | m + 1 => (injectiveSelfPeriodicityEquiv hS Y n m).trans
      (injectiveSelfExtensionShift hS Y (n + m))

/-- Zero iterations preserve the actual original Ext group. -/
@[simp]
theorem injectiveSelfPeriodicityEquiv_zero (hS : (ShortComplex.mk i p hip).ShortExact)
    [Injective I] (Y : C) (n : ℕ) :
    injectiveSelfPeriodicityEquiv hS Y n 0 = AddEquiv.refl _ := rfl

/-- Successor iteration is literal right composition with the actual original class. -/
@[simp]
theorem injectiveSelfPeriodicityEquiv_succ_apply (hS : (ShortComplex.mk i p hip).ShortExact)
    [Injective I] (Y : C) (n m : ℕ) (x : Ext Y X (n + 1)) :
    injectiveSelfPeriodicityEquiv hS Y n (m + 1) x =
      (injectiveSelfPeriodicityEquiv hS Y n m x).comp hS.extClass rfl := by
  change injectiveSelfExtensionShift hS Y (n + m)
    (injectiveSelfPeriodicityEquiv hS Y n m x) = _
  exact covariantDimensionShiftEquiv_apply hS Y (n + m) _

/-- The native degree identification for composing a positive Ext class with a power. -/
theorem injectivePeriodicityDegree (n m : ℕ) : (n + 1) + m = n + m + 1 :=
  Nat.add_right_comm n 1 m

/-- Every injective-middle iterate is literal right composition with the native Yoneda power. -/
theorem injectiveSelfPeriodicityEquiv_apply (hS : (ShortComplex.mk i p hip).ShortExact)
    [Injective I] (Y : C) (n m : ℕ) (x : Ext Y X (n + 1)) :
    injectiveSelfPeriodicityEquiv hS Y n m x =
      x.comp (selfExtensionPower hS m) (injectivePeriodicityDegree n m) := by
  induction m with
  | zero =>
    change x = x.comp (Ext.mk₀ (𝟙 X)) (add_zero (n + 1))
    exact (Ext.comp_mk₀_id x).symm
  | succ m ih =>
    rw [injectiveSelfPeriodicityEquiv_succ_apply, ih, selfExtensionPower_succ]
    exact Ext.comp_assoc x (selfExtensionPower hS m) hS.extClass
      (injectivePeriodicityDegree n m) rfl
      (by simpa only [Nat.add_succ] using congrArg (fun a => a + 1)
        (injectivePeriodicityDegree n m))

/-- Right composition with every native Yoneda power reflects zero in positive Ext degree. -/
@[simp]
theorem comp_selfExtensionPower_eq_zero_iff (hS : (ShortComplex.mk i p hip).ShortExact)
    [Injective I] (Y : C) (n m : ℕ) (x : Ext Y X (n + 1)) :
    x.comp (selfExtensionPower hS m) (injectivePeriodicityDegree n m) = 0 ↔ x = 0 := by
  rw [← injectiveSelfPeriodicityEquiv_apply]
  exact (injectiveSelfPeriodicityEquiv hS Y n m).map_eq_zero_iff

/-- Every actual source morphism commutes with every injective-middle periodicity iterate. -/
theorem injectiveSelfPeriodicityEquiv_source_naturality
    (hS : (ShortComplex.mk i p hip).ShortExact) [Injective I]
    {Y Y' : C} (f : Y ⟶ Y') (n m : ℕ) (x : Ext Y' X (n + 1)) :
    injectiveSelfPeriodicityEquiv hS Y n m ((Ext.mk₀ f).comp x (zero_add (n + 1))) =
      (Ext.mk₀ f).comp (injectiveSelfPeriodicityEquiv hS Y' n m x)
        (zero_add (n + m + 1)) := by
  rw [injectiveSelfPeriodicityEquiv_apply, injectiveSelfPeriodicityEquiv_apply]
  exact Ext.comp_assoc _ _ _ (zero_add (n + 1)) (injectivePeriodicityDegree n m)
    (by simpa only [zero_add] using injectivePeriodicityDegree n m)

/-- Injective-middle iterated periodicity is natural in the native contravariant source functor. -/
def injectiveSelfPeriodicityNatIso (hS : (ShortComplex.mk i p hip).ShortExact)
    [Injective I] (n m : ℕ) :
    contravariantFunctor X (n + 1) ≅ contravariantFunctor X (n + m + 1) :=
  NatIso.ofComponents (fun Y => (injectiveSelfPeriodicityEquiv hS Y.unop n m).toAddCommGrpIso)
    (fun {_ _} f => by
      ext x
      exact injectiveSelfPeriodicityEquiv_source_naturality hS f.unop n m x)

/-- Zero-step injective-middle periodicity is the identity on the actual source Ext functor. -/
@[simp]
theorem injectiveSelfPeriodicityNatIso_zero (hS : (ShortComplex.mk i p hip).ShortExact)
    [Injective I] (n : ℕ) :
    injectiveSelfPeriodicityNatIso hS n 0 = Iso.refl (contravariantFunctor X (n + 1)) := by
  apply Iso.ext
  ext Y x
  rfl

/-- Successive right-periodicity agrees with composition of the actual natural isomorphisms. -/
theorem injectiveSelfPeriodicityNatIso_succ (hS : (ShortComplex.mk i p hip).ShortExact)
    [Injective I] (n m : ℕ) :
    injectiveSelfPeriodicityNatIso hS n (m + 1) =
      injectiveSelfPeriodicityNatIso hS n m ≪≫ covariantDimensionShiftNatIso hS (n + m) := by
  apply Iso.ext
  ext Y x
  change injectiveSelfPeriodicityEquiv hS Y.unop n (m + 1) x =
    (covariantDimensionShiftIso hS Y.unop (n + m)).hom.hom
      (injectiveSelfPeriodicityEquiv hS Y.unop n m x)
  rw [injectiveSelfPeriodicityEquiv_succ_apply, covariantDimensionShiftIso_hom]
  rfl

/-- Nonsplit injective-middle self-extensions have nonzero native powers
in every positive degree. -/
theorem selfExtensionPower_ne_zero_of_injective (hS : (ShortComplex.mk i p hip).ShortExact)
    [Injective I] (hn : ¬ ∃ s : X ⟶ I, s ≫ p = 𝟙 X) (n : ℕ) :
    selfExtensionPower hS (n + 1) ≠ 0 := by
  induction n with
  | zero =>
    simpa only [selfExtensionPower_one] using extClass_ne_zero_of_no_section hS hn
  | succ n ih =>
    intro hzero
    rw [selfExtensionPower_succ] at hzero
    exact ih ((covariant_comp_eq_zero_iff hS X n _).mp hzero)

/-- The literal native Yoneda square is nonzero for an actual nonsplit
injective-middle self-extension. -/
theorem extClass_square_ne_zero_of_injective (hS : (ShortComplex.mk i p hip).ShortExact)
    [Injective I] (hn : ¬ ∃ s : X ⟶ I, s ≫ p = 𝟙 X) :
    hS.extClass.comp hS.extClass rfl ≠ 0 := by
  simpa only [selfExtensionPower_two] using selfExtensionPower_ne_zero_of_injective hS hn 1

end CategoryTheory.Abelian.Ext
