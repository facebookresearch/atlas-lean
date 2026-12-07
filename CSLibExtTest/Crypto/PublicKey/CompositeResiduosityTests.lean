/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.CompositeResiduosity
public import CSLibExt.Crypto.PublicKey.Assumptions

/-!
# Tests for decisional composite residuosity

Modulo $35^2 = 1225$, the units $1$ and $-1$ are their own 35th powers, and $36$ is a unit
but not a 35th power: its 24th power is $841$, while every 35th power raised to 24 is 1
by Euler's theorem and $\varphi(1225) = 840$. A test for $36$ consequently accepts with positive
probability only in the uniform-unit world. With an equal mixture of $35$ and $143$, a tester
that checks which modulus it received accepts with probability $1/2$ in each world. We also
check the admissible modulus condition for both outcomes and reject unequal prime bit lengths
regardless of the admissible class.
-/

namespace Cslib.Crypto.PublicKey.CompositeResiduosity

open Cslib.Crypto.Framework
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open scoped ENNReal

local notation "N₀" => (35 : ℕ+)
local notation "R₀" => ZMod ((N₀ : ℕ) ^ 2)

-- The toy modulus is the product of two distinct odd primes of the same bit length.
private theorem modulus35_factors : ∃ p q : ℕ,
    (N₀ : ℕ) = p * q ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ Odd p ∧ Odd q ∧ p.size = q.size :=
  ⟨5, 7, rfl, by decide, by decide, by decide, ⟨2, rfl⟩, ⟨3, rfl⟩, rfl⟩

private def minusOne : R₀ˣ := ZMod.unitOfCoprime 1224 (by decide)

private theorem minusOne_pow : minusOne ^ (N₀ : ℕ) = minusOne := by
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, minusOne, ZMod.coe_unitOfCoprime]
  decide

example : (1 : R₀ˣ) ∈ (dcrChallenge N₀ true).support :=
  (mem_support_dcrChallenge_true_iff N₀ 1).mpr ⟨1, one_pow _⟩

example : minusOne ∈ (dcrChallenge N₀ true).support :=
  (mem_support_dcrChallenge_true_iff N₀ minusOne).mpr ⟨minusOne, minusOne_pow⟩

example : dcrChallenge N₀ true 1 = dcrChallenge N₀ true minusOne := by
  simpa only [one_pow, minusOne_pow] using dcrChallenge_true_apply_pow_eq N₀ 1 minusOne

private def unit36 : R₀ˣ := ZMod.unitOfCoprime 36 (by decide)

private theorem totient_1225 : Nat.totient ((N₀ : ℕ) ^ 2) = 840 := by
  rw [show (N₀ : ℕ) ^ 2 = 5 ^ 2 * 7 ^ 2 by decide,
    Nat.totient_mul (by decide : Nat.Coprime (5 ^ 2) (7 ^ 2)),
    Nat.totient_prime_pow_succ (by decide : Nat.Prime 5) 1,
    Nat.totient_prime_pow_succ (by decide : Nat.Prime 7) 1]
  decide

private theorem unit36_no_root : ¬ ∃ r : R₀ˣ, r ^ (N₀ : ℕ) = unit36 := by
  rintro ⟨r, hr⟩
  have h : (r ^ (N₀ : ℕ)) ^ (24 : ℕ) = 1 := by
    rw [← pow_mul, show (N₀ : ℕ) * 24 = Nat.totient ((N₀ : ℕ) ^ 2) from totient_1225.symm]
    exact ZMod.pow_totient r
  rw [hr] at h
  have h' : ((36 : ℕ) : R₀) ^ (24 : ℕ) = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, unit36, ZMod.coe_unitOfCoprime]
      using congrArg Units.val h
  have h36 : ((36 : ℕ) : R₀) ^ (24 : ℕ) = 841 := by decide
  rw [h36] at h'
  exact (by decide : (841 : R₀) ≠ 1) h'

example : unit36 ∉ (dcrChallenge N₀ true).support := by
  rw [dcrChallenge_true_eq_map_pow, PMF.mem_support_map_iff]
  rintro ⟨r, _, hr⟩
  exact unit36_no_root ⟨r, hr⟩

private theorem random_mass_36 : dcrChallenge N₀ false unit36 = (840 : ℝ≥0∞)⁻¹ := by
  rw [dcrChallenge_false_apply, ZMod.card_units_eq_totient, totient_1225, Nat.cast_ofNat]

example (b : Bool) (μ : PMF Bool) : dcrExp (PMF.pure N₀) (fun _ _ => μ) b = μ := by
  rw [dcrExp_pure, PMF.bind_const]

private noncomputable def test36 (N : ℕ+) (z : (ZMod ((N : ℕ) ^ 2))ˣ) : PMF Bool :=
  PMF.pure (decide ((z : ZMod ((N : ℕ) ^ 2)).val = 36))

example : true ∉ (dcrExp (PMF.pure N₀) test36 true).support := by
  rw [dcrExp_pure, PMF.mem_support_bind_iff]
  rintro ⟨z, hz, hD⟩
  have hz36 : (z : R₀).val = 36 := by
    simpa only [test36, PMF.mem_support_pure_iff, eq_comm (a := true), decide_eq_true_eq] using hD
  have hval : (unit36 : R₀).val = 36 := by decide
  have heq : z = unit36 := Units.ext (ZMod.val_injective _ (hz36.trans hval.symm))
  exact unit36_no_root ((mem_support_dcrChallenge_true_iff N₀ unit36).mp (heq ▸ hz))

example : true ∈ (dcrExp (PMF.pure N₀) test36 false).support := by
  rw [dcrExp_pure, PMF.mem_support_bind_iff]
  refine ⟨unit36, (PMF.mem_support_iff _ _).mpr ?_, (PMF.mem_support_pure_iff _ _).mpr (by decide)⟩
  rw [random_mass_36]
  simp

private def modulusOfBit (b : Bool) : ℕ+ := if b then N₀ else 143

private noncomputable def twoModuli : PMF ℕ+ := (uniformOfFintype Bool).map modulusOfBit

-- A downstream tester can be written as a bind on powered units for a variable modulus.
example (D : (N : ℕ+) → (ZMod ((N : ℕ) ^ 2))ˣ → PMF Bool) :
    dcrExp twoModuli D true = twoModuli.bind (fun N =>
      (uniformOfFintype (ZMod ((N : ℕ) ^ 2))ˣ).bind fun r => D N (r ^ (N : ℕ))) := by
  simp only [dcrExp_eq_bind, dcrChallenge_true_eq_map_pow, PMF.bind_map, Function.comp_def]

private noncomputable def reportModulus (N : ℕ+) (_ : (ZMod ((N : ℕ) ^ 2))ˣ) : PMF Bool :=
  PMF.pure (decide (N = N₀))

-- The tester recovers the original fair coin from the sampled modulus in either world.
example (world : Bool) : dcrExp twoModuli reportModulus world true = (2 : ℝ≥0∞)⁻¹ := by
  have reportsBit (b : Bool) : decide (modulusOfBit b = N₀) = b := by
    cases b <;> decide
  have report (b : Bool) : (dcrChallenge (modulusOfBit b) world).bind
      (reportModulus (modulusOfBit b)) = PMF.pure b := by
    change (dcrChallenge (modulusOfBit b) world).bind
      (fun _ => PMF.pure (decide (modulusOfBit b = N₀))) = PMF.pure b
    rw [PMF.bind_const, reportsBit]
  rw [dcrExp_eq_bind, twoModuli, PMF.bind_map]
  simp only [Function.comp_def, report, PMF.bind_pure, uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat]

-- Supply the two factorizations independently, then use the opaque assumption's introduction rule.
example {Admissible : (ℕ → (N : ℕ+) → (ZMod ((N : ℕ) ^ 2))ˣ → PMF Bool) → Prop}
    (hsecurity : AsymptoticallySecure
      (fun _ D => advantage (dcrExp twoModuli D true) (dcrExp twoModuli D false)) Admissible) :
    DCRAssumption (fun _ => twoModuli) Admissible := by
  refine DCRAssumption.of_asymptoticallySecure (fun _ N hN => ?_) hsecurity
  obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hN
  cases b
  · exact ⟨11, 13, rfl, by decide, by decide, by decide, ⟨5, rfl⟩, ⟨6, rfl⟩, rfl⟩
  · exact modulus35_factors

-- The factors 3 and 5 are odd and distinct but have different bit lengths.
example : ¬ DCRAssumption (fun _ => PMF.pure 15) (fun _ => False) := by
  intro h
  obtain ⟨p, q, hpq, hp, hq, _, _, _, hsize⟩ :=
    h.modulus_factors 0 ((PMF.mem_support_pure_iff (15 : ℕ+) 15).mpr rfl)
  rcases Assumptions.eq_or_eq_of_mul_eq (by decide : Nat.Prime 3) (by decide : Nat.Prime 5)
    hpq.symm hp.one_lt hq.one_lt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (by decide : (3 : ℕ).size ≠ (5 : ℕ).size) hsize
  · exact (by decide : (5 : ℕ).size ≠ (3 : ℕ).size) hsize

-- A security reduction can take the two-world advantage directly in framework form.
example {gen : ℕ → PMF ℕ+}
    {Admissible : (ℕ → (N : ℕ+) → (ZMod ((N : ℕ) ^ 2))ˣ → PMF Bool) → Prop}
    (h : DCRAssumption gen Admissible) :
    AsymptoticallySecure (fun n D => advantage (dcrExp (gen n) D true) (dcrExp (gen n) D false))
      Admissible :=
  h.asymptoticallySecure

end Cslib.Crypto.PublicKey.CompositeResiduosity
