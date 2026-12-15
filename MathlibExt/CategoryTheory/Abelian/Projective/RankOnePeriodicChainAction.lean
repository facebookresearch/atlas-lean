/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.RankOnePeriodicNormalFormComposition
public import MathlibExt.CategoryTheory.Abelian.Projective.RankOnePeriodicAnySourceNaturality
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionHomotopyExtAction

/-!
# Original chain-map actions through periodic normal forms

An arbitrary actual chain map earns its base from the original
augmentation. The existing periodic normal form and native homotopy then
compute its action in every Ext degree. The original degree-zero chart
controls the entire action, and composition retains the original scalar
order. No augmented base map or constant-coordinate premise is supplied.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w u

namespace CategoryTheory.ProjectiveResolution.RankOnePeriodic

variable {R : Type u} [CommRing R]
variable {A B D : ModuleCat.{u} R}
variable (P : ProjectiveResolution A) (Q : ProjectiveResolution B) (S : ProjectiveResolution D)
variable (a : R) (eP : ∀ n : ℕ, P.complex.X n ≅ regular R)
variable (eQ : ∀ n : ℕ, Q.complex.X n ≅ regular R)
variable (eS : ∀ n : ℕ, S.complex.X n ≅ regular R)
variable (heP : ∀ n : ℕ, P.complex.d (n + 1) n ≫ (eP n).hom =
  (eP (n + 1)).hom ≫ scalarMap a)
variable (heQ : ∀ n : ℕ, Q.complex.d (n + 1) n ≫ (eQ n).hom =
  (eQ (n + 1)).hom ≫ scalarMap a)
variable (heS : ∀ n : ℕ, S.complex.d (n + 1) n ≫ (eS n).hom =
  (eS (n + 1)).hom ≫ scalarMap a)

/-- The existing normal form retains the earned original base of every actual chain map. -/
theorem normalForm_chainBase (u : P.complex ⟶ Q.complex) :
    chainBaseMap P Q (normalFormHom P Q a eP eQ heP heQ (homOfChainMap P Q u)).hom =
      chainBaseMap P Q u :=
  chainBaseMap_of_hom P Q (normalFormHom P Q a eP eQ heP heQ (homOfChainMap P Q u))

/-- The actual normal-form component is read from the original degree-zero chart. -/
theorem normalForm_chain_component (u : P.complex ⟶ Q.complex) (n : ℕ) :
    (normalFormHom P Q a eP eQ heP heQ (homOfChainMap P Q u)).hom.f n =
      normalTerm P Q eP eQ (mapCoordinate P Q eP eQ (homOfChainMap P Q u) 0) n := by
  rw [normalFormHom_hom, normalChainMap_f]

/-- The actual original chain map and its existing normal form represent the same homotopy class. -/
theorem normalForm_chain_quotient (u : P.complex ⟶ Q.complex) :
    (HomotopyCategory.quotient (ModuleCat R) _).map u =
      (HomotopyCategory.quotient (ModuleCat R) _).map
        (normalFormHom P Q a eP eQ heP heQ (homOfChainMap P Q u)).hom :=
  HomotopyCategory.eq_of_homotopy _ _
    (normalFormHomotopy P Q a eP eQ heP heQ (homOfChainMap P Q u))

/-- Native homotopies make the actual normalized class independent of chain-map representatives. -/
theorem normalForm_chain_homotopy {u v : P.complex ⟶ Q.complex} (H : Homotopy u v) :
    (HomotopyCategory.quotient (ModuleCat R) _).map
        (normalFormHom P Q a eP eQ heP heQ (homOfChainMap P Q u)).hom =
      (HomotopyCategory.quotient (ModuleCat R) _).map
        (normalFormHom P Q a eP eQ heP heQ (homOfChainMap P Q v)).hom := by
  rw [← normalForm_chain_quotient, ← normalForm_chain_quotient]
  exact HomotopyCategory.eq_of_homotopy _ _ H

/-- Normalizing an actual composite is the composite of the two existing actual normal forms. -/
theorem normalForm_chain_comp (u : P.complex ⟶ Q.complex) (v : Q.complex ⟶ S.complex) :
    (normalFormHom P S a eP eS heP heS (homOfChainMap P S (u ≫ v))).hom =
      (normalFormHom P Q a eP eQ heP heQ (homOfChainMap P Q u)).hom ≫
        (normalFormHom Q S a eQ eS heQ heS (homOfChainMap Q S v)).hom := by
  have hc : mapCoordinate P S eP eS (homOfChainMap P S (u ≫ v)) 0 =
      mapCoordinate P Q eP eQ (homOfChainMap P Q u) 0 *
        mapCoordinate Q S eQ eS (homOfChainMap Q S v) 0 := by
    simpa only [mapCoordinate, projectedTerm, homOfChainMap_hom, Hom.comp_hom,
      HomologicalComplex.comp_f] using
        mapCoordinate_comp P Q S eP eQ eS (homOfChainMap P Q u) (homOfChainMap Q S v) 0
  rw [normalFormHom_hom, normalFormHom_hom, normalFormHom_hom, hc]
  exact (normalChainMap_comp P Q S a eP eQ eS heP heQ heS _ _).symm

variable [HasExt.{w} (ModuleCat.{u} R)]

/-- The original arbitrary chain map acts in every native Ext degree by its existing normal form. -/
theorem chainExtAction_normalForm (u : P.complex ⟶ Q.complex) (M : ModuleCat.{u} R)
    (n : ℕ) (α : Ext.{w} B M n) : chainExtAction P Q u M n α =
      chainExtAction P Q
        (normalFormHom P Q a eP eQ heP heQ (homOfChainMap P Q u)).hom M n α :=
  chainExtAction_homotopy P Q
    (normalFormHomotopy P Q a eP eQ heP heQ (homOfChainMap P Q u)) n α

/-- Every native Ext term reads the actual normalized component from the original chart. -/
theorem chainExtAction_normalForm_extMk (u : P.complex ⟶ Q.complex) (n : ℕ)
    {M : ModuleCat.{u} R} (f : Q.complex.X n ⟶ M)
    (hf : Q.complex.d (n + 1) n ≫ f = 0) :
    chainExtAction P Q u M n (Q.extMk f (n + 1) rfl hf) =
      P.extMk (normalTerm P Q eP eQ (mapCoordinate P Q eP eQ (homOfChainMap P Q u) 0) n ≫ f)
        (n + 1) rfl (by
          have hc : P.complex.d (n + 1) n ≫
              ((normalFormHom P Q a eP eQ heP heQ (homOfChainMap P Q u)).hom.f n ≫ f) = 0 := by
            rw [← (normalFormHom P Q a eP eQ heP heQ (homOfChainMap P Q u)).hom.comm_assoc,
              hf, comp_zero]
          simpa only [normalForm_chain_component] using hc) := by
  rw [chainExtAction_normalForm P Q a eP eQ heP heQ u M n (Q.extMk f (n + 1) rfl hf),
    chainExtAction_extMk, normalForm_chain_component]

/-- Normalization retains the actual original native source morphism on every Ext class. -/
theorem chainExtAction_normalForm_base (u : P.complex ⟶ Q.complex) (M : ModuleCat.{u} R)
    (n : ℕ) (α : Ext.{w} B M n) :
    chainExtAction P Q (normalFormHom P Q a eP eQ heP heQ (homOfChainMap P Q u)).hom M n α =
      (Ext.mk₀ (chainBaseMap P Q u)).comp α (zero_add n) :=
  chainExtAction_of_hom P Q
    (normalFormHom P Q a eP eQ heP heQ (homOfChainMap P Q u)) n α

/-- Native periodic Yoneda powers transport along the actual earned chain-map base. -/
theorem chainExtAction_yonedaPower (u : P.complex ⟶ Q.complex) (n : ℕ) :
    chainExtAction P Q u B n (yonedaPower Q a eQ heQ n) =
      (yonedaPower P a eP heP n).comp (Ext.mk₀ (chainBaseMap P Q u)) (add_zero n) := by
  change (Ext.mk₀ (chainBaseMap P Q u)).comp (yonedaPower Q a eQ heQ n) (zero_add n) = _
  exact (yonedaPower_anySource_naturality P Q a eP eQ heP heQ (homOfChainMap P Q u) n).symm

end CategoryTheory.ProjectiveResolution.RankOnePeriodic
