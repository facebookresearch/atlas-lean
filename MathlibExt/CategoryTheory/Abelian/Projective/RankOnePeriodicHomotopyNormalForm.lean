/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.RankOnePeriodicCoordinates

/-!
# Constant-scalar normal forms of actual periodic resolution morphisms

For two given native rank-one resolutions with the same repeated scalar,
an actual augmented resolution morphism determines its original scalar in
degree zero. That scalar gives a constant-term native resolution map with
the same augmentation. Native projective-resolution comparison provides
the homotopy. Original quotient coordinates of every degree have the same
value, derived from the actual differential square and scalar exactness.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.ProjectiveResolution.RankOnePeriodic

variable {R : Type u} [CommRing R]
variable {A B : ModuleCat.{u} R} (P : ProjectiveResolution A) (Q : ProjectiveResolution B)
variable (a : R) (eP : ∀ n : ℕ, P.complex.X n ≅ regular R)
variable (eQ : ∀ n : ℕ, Q.complex.X n ≅ regular R)
variable (heP : ∀ n : ℕ, P.complex.d (n + 1) n ≫ (eP n).hom =
  (eP (n + 1)).hom ≫ scalarMap a)
variable (heQ : ∀ n : ℕ, Q.complex.d (n + 1) n ≫ (eQ n).hom =
  (eQ (n + 1)).hom ≫ scalarMap a)
variable {f : A ⟶ B} (φ : ProjectiveResolution.Hom P Q f)

/-- The scalar of the actual projected degree-n map, read on the original free unit. -/
def mapCoordinate (n : ℕ) : R :=
  (eQ n).hom (φ.hom.f n ((eP n).inv (1 : R)))

/-- The original projected free-module map. -/
def projectedTerm (n : ℕ) : regular R ⟶ regular R :=
  (eP n).inv ≫ φ.hom.f n ≫ (eQ n).hom

theorem projectedTerm_scalar (n : ℕ) :
    projectedTerm P Q eP eQ φ n = scalarMap (mapCoordinate P Q eP eQ φ n) := by
  ext r
  have h := (projectedTerm P Q eP eQ φ n).hom.map_smul r (1 : R)
  change projectedTerm P Q eP eQ φ n (r * 1) =
    r * projectedTerm P Q eP eQ φ n (1 : R) at h
  change projectedTerm P Q eP eQ φ n r = mapCoordinate P Q eP eQ φ n * r
  simpa only [mul_one, projectedTerm, mapCoordinate, ModuleCat.comp_apply, mul_comm] using h

@[reassoc]
theorem mapCoordinate_chart (n : ℕ) : φ.hom.f n ≫ (eQ n).hom =
    (eP n).hom ≫ scalarMap (mapCoordinate P Q eP eQ φ n) := by
  apply (cancel_epi (eP n).inv).1
  simpa only [projectedTerm, Category.assoc, Iso.inv_hom_id_assoc] using
    projectedTerm_scalar P Q eP eQ φ n

/-- The original constant-scalar term map through the actual free charts. -/
def normalTerm (c : R) (n : ℕ) : P.complex.X n ⟶ Q.complex.X n :=
  (eP n).hom ≫ scalarMap c ≫ (eQ n).inv

@[reassoc (attr := simp)]
theorem normalTerm_chart (c : R) (n : ℕ) : normalTerm P Q eP eQ c n ≫ (eQ n).hom =
    (eP n).hom ≫ scalarMap c := by
  simp only [normalTerm, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem actualTerm_normal (n : ℕ) : φ.hom.f n =
    normalTerm P Q eP eQ (mapCoordinate P Q eP eQ φ n) n := by
  apply (cancel_mono (eQ n).hom).1
  rw [normalTerm_chart, mapCoordinate_chart]

/-- The original repeated scalar commutes with the actual constant term map. -/
theorem normalTerm_comm (c : R) (n : ℕ) :
    normalTerm P Q eP eQ c (n + 1) ≫ Q.complex.d (n + 1) n =
      P.complex.d (n + 1) n ≫ normalTerm P Q eP eQ c n := by
  have hL : (normalTerm P Q eP eQ c (n + 1) ≫ Q.complex.d (n + 1) n) ≫ (eQ n).hom =
      (eP (n + 1)).hom ≫ (scalarMap c ≫ scalarMap a) := by
    dsimp only [normalTerm]
    rw [Category.assoc, heQ n]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hR : (P.complex.d (n + 1) n ≫ normalTerm P Q eP eQ c n) ≫ (eQ n).hom =
      (eP (n + 1)).hom ≫ (scalarMap a ≫ scalarMap c) := by
    rw [Category.assoc, normalTerm_chart, ← Category.assoc, heP n, Category.assoc]
  apply (cancel_mono (eQ n).hom).1
  rw [hL, hR, scalarMap_comp, scalarMap_comp, mul_comm c a]

/-- The actual constant-scalar native chain map. -/
def normalChainMap (c : R) : P.complex ⟶ Q.complex :=
  ChainComplex.ofHom (normalTerm P Q eP eQ c) (normalTerm_comm P Q a eP eQ heP heQ c)

@[simp] theorem normalChainMap_f (c : R) (n : ℕ) :
    (normalChainMap P Q a eP eQ heP heQ c).f n = normalTerm P Q eP eQ c n := rfl

/-- Its degree-zero augmentation is the original morphism's augmentation. -/
def normalFormHom : ProjectiveResolution.Hom P Q f where
  hom := normalChainMap P Q a eP eQ heP heQ (mapCoordinate P Q eP eQ φ 0)
  hom_f_zero_comp_π_f_zero := by
    rw [normalChainMap_f, ← actualTerm_normal P Q eP eQ φ 0]
    exact φ.hom_f_zero_comp_π_f_zero

@[simp] theorem normalFormHom_hom : (normalFormHom P Q a eP eQ heP heQ φ).hom =
    normalChainMap P Q a eP eQ heP heQ (mapCoordinate P Q eP eQ φ 0) := rfl

/-- Native comparison gives an actual homotopy, without a homotopy or comparison input. -/
def normalFormHomotopy : Homotopy φ.hom (normalFormHom P Q a eP eQ heP heQ φ).hom :=
  ProjectiveResolution.liftHomotopy f φ.hom (normalFormHom P Q a eP eQ heP heQ φ).hom
    φ.hom_comp_π (normalFormHom P Q a eP eQ heP heQ φ).hom_comp_π

/-- Every actual differential square retains the original recurrence of the coordinate scalars. -/
theorem mapCoordinate_recurrence (n : ℕ) :
    a * mapCoordinate P Q eP eQ φ (n + 1) = a * mapCoordinate P Q eP eQ φ n := by
  have hL : (φ.hom.f (n + 1) ≫ Q.complex.d (n + 1) n) ≫ (eQ n).hom =
      (eP (n + 1)).hom ≫
        (scalarMap (mapCoordinate P Q eP eQ φ (n + 1)) ≫ scalarMap a) := by
    rw [Category.assoc, heQ n, ← Category.assoc, mapCoordinate_chart, Category.assoc]
  have hR : (P.complex.d (n + 1) n ≫ φ.hom.f n) ≫ (eQ n).hom =
      (eP (n + 1)).hom ≫ (scalarMap a ≫ scalarMap (mapCoordinate P Q eP eQ φ n)) := by
    rw [Category.assoc, mapCoordinate_chart, ← Category.assoc, heP n, Category.assoc]
  have h := congrArg (fun ψ => ψ ≫ (eQ n).hom) (φ.hom.comm (n + 1) n)
  rw [hL, hR] at h
  have hc := (cancel_epi (eP (n + 1)).hom).1 h
  have h₁ := ConcreteCategory.congr_hom hc (1 : R)
  simpa only [ModuleCat.comp_apply, scalarMap_apply, mul_one, mul_comm] using h₁

/-- Scalar exactness makes every original quotient coordinate equal to the preceding one. -/
theorem mapCoordinate_quotient_succ (n : ℕ) :
    quotient Q eQ (mapCoordinate P Q eP eQ φ (n + 1)) =
      quotient Q eQ (mapCoordinate P Q eP eQ φ n) := by
  have h₀ : scalarMap a (mapCoordinate P Q eP eQ φ (n + 1) -
      mapCoordinate P Q eP eQ φ n) = 0 := by
    change a * (mapCoordinate P Q eP eQ φ (n + 1) - mapCoordinate P Q eP eQ φ n) = 0
    rw [mul_sub, mapCoordinate_recurrence P Q a eP eQ heP heQ φ n, sub_self]
  obtain ⟨c, hc⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (scalarMap_exact Q a eQ heQ) _ h₀
  have hq : quotient Q eQ (mapCoordinate P Q eP eQ φ (n + 1) -
      mapCoordinate P Q eP eQ φ n) = 0 := by
    rw [← hc]
    exact ConcreteCategory.congr_hom (scalarMap_quotient Q a eQ heQ) c
  rw [(quotient Q eQ).hom.map_sub] at hq
  exact sub_eq_zero.mp hq

/-- All actual quotient coordinates retain the original degree-zero coordinate. -/
theorem mapCoordinate_quotient_constant (n : ℕ) :
    quotient Q eQ (mapCoordinate P Q eP eQ φ n) =
      quotient Q eQ (mapCoordinate P Q eP eQ φ 0) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (mapCoordinate_quotient_succ P Q a eP eQ heP heQ φ n).trans ih

end CategoryTheory.ProjectiveResolution.RankOnePeriodic
