/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.RankOnePeriodicPeriodicity

/-!
# Powers of the actual original periodic Yoneda unit

The powers are recursively formed with native Yoneda composition, starting
with the original identity class. Their original coefficient values have
the recursively computed alternating integer phase. A nontrivial original
quotient therefore gives nonzero powers in every degree.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w u

namespace CategoryTheory.ProjectiveResolution.RankOnePeriodic

variable {R : Type u} [CommRing R]
variable [HasExt.{w} (ModuleCat.{u} R)]
variable {A : ModuleCat.{u} R} (P : ProjectiveResolution A)
variable (a : R) (e : ∀ n : ℕ, P.complex.X n ≅ regular R)
variable (he : ∀ n : ℕ, P.complex.d (n + 1) n ≫ (e n).hom =
  (e (n + 1)).hom ≫ scalarMap a)

/-- The original quotient unit as a coefficient cycle, using its earned annihilation law. -/
abbrev quotientCycle : cycles a A :=
  ⟨quotient P e (1 : R), scalar_quotient_zero P a e he (quotient P e (1 : R))⟩

/-- The phase records the actual signed unit action at each successive Ext degree. -/
def powerPhase : ℕ → ℤˣ
  | 0 => 1
  | n + 1 => (n : ℤ).negOnePow * powerPhase n

@[simp] theorem powerPhase_zero : powerPhase 0 = 1 := rfl
@[simp] theorem powerPhase_succ (n : ℕ) :
    powerPhase (n + 1) = (n : ℤ).negOnePow * powerPhase n := rfl

/-- Actual powers of the same native Yoneda unit, never defined by an inverse reader. -/
def yonedaPower : (n : ℕ) → Ext.{w} A A n :=
  Nat.rec (Ext.mk₀ (𝟙 A))
    (fun n α => (yonedaUnit P a e he).comp α (by omega))

@[simp] theorem yonedaPower_zero : yonedaPower P a e he 0 = Ext.mk₀ (𝟙 A) := rfl
@[simp] theorem yonedaPower_succ (n : ℕ) : yonedaPower P a e he (n + 1) =
    (yonedaUnit P a e he).comp (yonedaPower P a e he n) (by omega) := rfl

/-- Every positive actual power retains its original quotient-unit value and computed phase. -/
theorem yonedaPower_positiveClass (n : ℕ) : yonedaPower P a e he (n + 1) =
    positiveClass P a e he A n (powerPhase (n + 1) • quotientCycle P a e he) := by
  induction n with
  | zero =>
    rw [yonedaPower_succ, yonedaPower_zero, Ext.comp_mk₀_id, powerPhase_succ,
      powerPhase_zero, Int.negOnePow_zero, one_mul, one_smul]
    exact yonedaUnit_eq_positiveClass P a e he
  | succ n ih =>
    rw [yonedaPower_succ, ih, yonedaUnit_comp_positiveClass, smul_smul,
      show (n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by omega, ← powerPhase_succ]

/-- Native associativity identifies the product of actual powers with the actual summed power. -/
theorem yonedaPower_comp (n m t : ℕ) (h : n + m = t) :
    (yonedaPower P a e he n).comp (yonedaPower P a e he m) h =
      yonedaPower P a e he t := by
  induction n generalizing m t with
  | zero =>
    simp only [Nat.zero_add] at h
    subst t
    rw [yonedaPower_zero]
    exact Ext.mk₀_id_comp _
  | succ n ih =>
    have ht : t = n + m + 1 := by omega
    subst t
    rw [yonedaPower_succ]
    calc
      _ = (yonedaUnit P a e he).comp
          ((yonedaPower P a e he n).comp (yonedaPower P a e he m) rfl) (by omega) :=
        Ext.comp_assoc _ _ _ (by omega) rfl (by omega)
      _ = (yonedaUnit P a e he).comp (yonedaPower P a e he (n + m)) (by omega) := by
        rw [ih m (n + m) rfl]
      _ = yonedaPower P a e he (n + m + 1) := rfl

/-- The original nonzero quotient unit is not killed by the computed integer phase. -/
theorem quotientCycle_phase_ne_zero [Nontrivial A] (n : ℕ) :
    powerPhase n • quotient P e (1 : R) ≠ 0 := by
  intro h
  apply quotient_one_ne_zero P e
  simpa only [inv_smul_smul, smul_zero] using
    congrArg (fun x : A => (powerPhase n)⁻¹ • x) h

/-- All positive powers are nonzero, from the original coefficient value and native boundary law. -/
theorem yonedaPower_succ_ne_zero [Nontrivial A] (n : ℕ) :
    yonedaPower P a e he (n + 1) ≠ 0 := by
  intro h
  rw [yonedaPower_positiveClass] at h
  obtain ⟨y, hy⟩ := (positiveClass_eq_zero_iff P a e he A n _).1 h
  have hx : (powerPhase (n + 1) • quotientCycle P a e he).val = 0 :=
    hy.symm.trans (scalar_quotient_zero P a e he y)
  apply quotientCycle_phase_ne_zero P e (n + 1)
  simpa only [cycles_units_smul_val, quotientCycle] using hx

/-- The same original Yoneda unit has nonzero actual powers in every native Ext degree. -/
theorem yonedaPower_ne_zero [Nontrivial A] (n : ℕ) : yonedaPower P a e he n ≠ 0 := by
  cases n with
  | zero =>
    intro h
    rw [yonedaPower_zero, Ext.mk₀_eq_zero_iff] at h
    have h₀ := ConcreteCategory.congr_hom h (quotient P e (1 : R))
    apply quotient_one_ne_zero P e
    simpa only [ModuleCat.id_apply] using h₀
  | succ n => exact yonedaPower_succ_ne_zero P a e he n

end CategoryTheory.ProjectiveResolution.RankOnePeriodic
