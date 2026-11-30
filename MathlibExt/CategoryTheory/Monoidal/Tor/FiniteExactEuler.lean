/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteExactData
public import MathlibExt.RingTheory.Length.ExactEulerChain
public meta import Lean.Elab.Tactic.Omega
public meta import Mathlib.Tactic.Ring

/-!
# Finite Tor Euler additivity in nonsplit coefficient sequences

For a short-exact sequence of first coefficients, finite endpoint Tor data construct middle
data and an additive Euler characteristic. The signed formula also holds for independently
chosen finite data for all three terms, and gives subtraction formulas when the left or
right data are constructed by the two-out-of-three results.

The proof uses the native Tor exact windows, the exact-pair module-length identity and
its consecutive-range telescoping law. The coefficient sequence need not split, either
coefficient may be nonflat, and the chosen finite cutoffs may differ.
-/

public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.FiniteTorData

variable (R : Type u) [CommRing R]

private abbrev moduleLength (X : ModuleCat.{u} R) : ℤ := (Module.length R X).toNat
private abbrev rangeLength {X Y : ModuleCat.{u} R} (f : X ⟶ Y) : ℤ :=
  (Module.length R (LinearMap.range f.hom)).toNat

private lemma pair_length (Q : ShortComplex (ModuleCat.{u} R)) (hQ : Q.Exact)
    (hM : Module.length R Q.X₂ ≠ ⊤) :
    moduleLength R Q.X₂ = rangeLength R Q.f + rangeLength R Q.g := by
  have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact Q).mp hQ
  have hn := Module.exactPair_length_toNat R Q.f.hom Q.g.hom he hM
  exact_mod_cast hn

private lemma rangeLength_of_epi {X Y : ModuleCat.{u} R} (g : X ⟶ Y) [Epi g] :
    rangeLength R g = moduleLength R Y := by
  have hr : LinearMap.range g.hom = ⊤ :=
    LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective g).mp inferInstance)
  change ((Module.length R (LinearMap.range g.hom)).toNat : ℤ) =
    ((Module.length R Y).toNat : ℤ)
  rw [hr]
  exact congrArg (fun n : ENat => (n.toNat : ℤ))
    (Submodule.topEquiv : (⊤ : Submodule R Y) ≃ₗ[R] Y).length_eq

private lemma euler_as_sum {M N : ModuleCat.{u} R} (h : FiniteTorData R M N)
    (c : ℕ) (hc : h.cutoff ≤ c) :
    torEulerCharacteristic R h =
      ∑ j ∈ Finset.range (c + 1), (-1 : ℤ) ^ j *
        moduleLength R (((Tor (ModuleCat.{u} R) j).obj M).obj N) := by
  let h' : FiniteTorData R M N :=
    { cutoff := c + 1
      length_ne_top := fun j _hj => length_ne_top_all R h j
      vanishes := fun j hj => h.vanishes j (hc.trans ((Nat.le_succ c).trans hj)) }
  exact torEulerCharacteristic_eq_of_data R h h'

/-- For a short exact sequence `0 → A → B → C → 0` and any coefficient `N`, finite
endpoint data give `χ_Tor(B,N) = χ_Tor(A,N) + χ_Tor(C,N)`. The middle data are constructed
by `ofExactMiddle`, and the sequence need not split. -/
theorem euler_ofExactMiddle (N : ModuleCat.{u} R)
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (h₁ : FiniteTorData R S.X₁ N) (h₃ : FiniteTorData R S.X₃ N) :
    torEulerCharacteristic R (ofExactMiddle R N hS h₁ h₃) =
      torEulerCharacteristic R h₁ + torEulerCharacteristic R h₃ := by
  let h₂ := ofExactMiddle R N hS h₁ h₃
  let c := max (max h₁.cutoff h₃.cutoff) h₂.cutoff
  let A (j : ℕ) := ((Tor (ModuleCat.{u} R) j).obj S.X₁).obj N
  let B (j : ℕ) := ((Tor (ModuleCat.{u} R) j).obj S.X₂).obj N
  let C (j : ℕ) := ((Tor (ModuleCat.{u} R) j).obj S.X₃).obj N
  let f (j : ℕ) : A j ⟶ B j := ((Tor (ModuleCat.{u} R) j).map S.f).app N
  let g (j : ℕ) : B j ⟶ C j := ((Tor (ModuleCat.{u} R) j).map S.g).app N
  let d (j : ℕ) : C (j + 1) ⟶ A j :=
    ModuleCat.UniverseTensor.nativeTorConnectingFirst.{u, 0} R N S hS j
  let a (j : ℕ) := moduleLength R (A j) - moduleLength R (B j) + moduleLength R (C j)
  let r (j : ℕ) := rangeLength R (d j)
  have hA (j : ℕ) : moduleLength R (A j) = r j + rangeLength R (f j) := by
    let W := ModuleCat.UniverseTensor.nativeTorLongExactWindowFirst.{u, 0} R N S hS j
    let hW := ModuleCat.UniverseTensor.nativeTorLongExactWindowFirst_exact.{u, 0} R N S hS j
    let Q := W.sc' hW.toIsComplex 2 3 4 (by decide) (by decide) (by decide)
    exact pair_length R Q (hW.exact' 2 3 4 (by decide) (by decide) (by decide))
      (length_ne_top_all R h₁ j)
  have hB (j : ℕ) : moduleLength R (B j) = rangeLength R (f j) + rangeLength R (g j) := by
    let W := ModuleCat.UniverseTensor.nativeTorLongExactWindowFirst.{u, 0} R N S hS j
    let hW := ModuleCat.UniverseTensor.nativeTorLongExactWindowFirst_exact.{u, 0} R N S hS j
    let Q := W.sc' hW.toIsComplex 3 4 5 (by decide) (by decide) (by decide)
    exact pair_length R Q (hW.exact' 3 4 5 (by decide) (by decide) (by decide))
      (length_ne_top_all R h₂ j)
  have hC (j : ℕ) : moduleLength R (C (j + 1)) = rangeLength R (g (j + 1)) + r j := by
    let W := ModuleCat.UniverseTensor.nativeTorLongExactWindowFirst.{u, 0} R N S hS j
    let hW := ModuleCat.UniverseTensor.nativeTorLongExactWindowFirst_exact.{u, 0} R N S hS j
    let Q := W.sc' hW.toIsComplex 1 2 3 (by decide) (by decide) (by decide)
    exact pair_length R Q (hW.exact' 1 2 3 (by decide) (by decide) (by decide))
      (length_ne_top_all R h₃ (j + 1))
  have hg0 : Epi (g 0) :=
    ModuleCat.UniverseTensor.nativeTor_epi_zero_first.{u, 0} R N S hS
  letI : Epi (g 0) := hg0
  have hC0 : rangeLength R (g 0) = moduleLength R (C 0) := rangeLength_of_epi R (g 0)
  have ha0 : a 0 = r 0 := by
    dsimp only [a]
    rw [hA 0, hB 0]
    omega
  have hastep : ∀ j < c, a (j + 1) = r j + r (j + 1) := by
    intro j _hj
    dsimp only [a]
    rw [hA (j + 1), hB (j + 1), hC j]
    omega
  have hsum := Module.alternating_sum_of_consecutive_ranges a r c ha0 hastep
  have hzero : IsZero (C (c + 1)) :=
    h₃.vanishes (c + 1)
      ((le_max_right h₁.cutoff h₃.cutoff).trans
        ((le_max_left _ _).trans (Nat.le_succ c)))
  have hd : d c = 0 := hzero.eq_of_src _ _
  have hr : r c = 0 := by
    change ((Module.length R (LinearMap.range (d c).hom)).toNat : ℤ) = 0
    rw [hd]
    change ((Module.length R (LinearMap.range (0 : C (c + 1) →ₗ[R] A c))).toNat : ℤ) = 0
    rw [LinearMap.range_zero]
    have hl : Module.length R (⊥ : Submodule R (A c)) = 0 :=
      Module.length_eq_zero_iff.mpr inferInstance
    simpa only [hl, ENat.toNat_zero, Nat.cast_zero]
  rw [hr, mul_zero] at hsum
  have hχ₁ := euler_as_sum R h₁ c ((le_max_left _ _).trans (le_max_left _ _))
  have hχ₂ := euler_as_sum R h₂ c (le_max_right _ _)
  have hχ₃ := euler_as_sum R h₃ c ((le_max_right _ _).trans (le_max_left _ _))
  have hseparate :
      (∑ j ∈ Finset.range (c + 1), (-1 : ℤ) ^ j * a j) =
        torEulerCharacteristic R h₁ - torEulerCharacteristic R h₂ +
          torEulerCharacteristic R h₃ := by
    rw [hχ₁, hχ₂, hχ₃, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _hj
    dsimp only [a, A, B, C]
    ring
  change torEulerCharacteristic R h₂ = _
  omega

/-- The signed Tor Euler sum of a short exact coefficient sequence is zero.
All three finite data may be chosen independently, with arbitrary valid cutoffs. -/
theorem euler_exact (N : ModuleCat.{u} R)
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (h₁ : FiniteTorData R S.X₁ N) (h₂ : FiniteTorData R S.X₂ N)
    (h₃ : FiniteTorData R S.X₃ N) :
    torEulerCharacteristic R h₁ - torEulerCharacteristic R h₂ +
      torEulerCharacteristic R h₃ = 0 := by
  have hm := euler_ofExactMiddle R N hS h₁ h₃
  have hi := torEulerCharacteristic_eq_of_data R
    (ofExactMiddle R N hS h₁ h₃) h₂
  omega

/-- For finite middle and right Tor data in a short exact coefficient sequence,
the left data constructed by `ofExactLeft` have Euler characteristic `χ_B - χ_C`. -/
theorem euler_ofExactLeft (N : ModuleCat.{u} R)
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (h₂ : FiniteTorData R S.X₂ N) (h₃ : FiniteTorData R S.X₃ N) :
    torEulerCharacteristic R (ofExactLeft R N hS h₂ h₃) =
      torEulerCharacteristic R h₂ - torEulerCharacteristic R h₃ := by
  have h := euler_exact R N hS (ofExactLeft R N hS h₂ h₃) h₂ h₃
  omega

/-- For finite left and middle Tor data in a short exact coefficient sequence,
the right data constructed by `ofExactRight` have Euler characteristic `χ_B - χ_A`. -/
theorem euler_ofExactRight (N : ModuleCat.{u} R)
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (h₁ : FiniteTorData R S.X₁ N) (h₂ : FiniteTorData R S.X₂ N) :
    torEulerCharacteristic R (ofExactRight R N hS h₁ h₂) =
      torEulerCharacteristic R h₂ - torEulerCharacteristic R h₁ := by
  have h := euler_exact R N hS h₁ h₂ (ofExactRight R N hS h₁ h₂)
  omega

end CategoryTheory.FiniteTorData
