/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.AcyclicKeyChain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# Tests for acyclic chains of encrypted secret keys

The toy ciphertext records the recipient, the bit, and a fair coin. This deliberately has
no security: each coordinate makes a different part of the chain law observable.
-/

namespace Cslib.Crypto.HomomorphicTests

open Cslib.Crypto.Framework Cslib.Crypto.Homomorphic Computability
open scoped BigOperators ENNReal

private abbrev ToyCipher := Bool × Bool × Bool

private noncomputable def toy : PKEScheme Bool Bool Bool ToyCipher where
  gen := (Cslib.Probability.PMF.uniformOfFintype Bool).map fun b => (b, !b)
  enc pk b := (Cslib.Probability.PMF.uniformOfFintype Bool).map fun r => (pk, b, r)
  dec _ x := some x.2.1

private def secretCode : Encoding Bool Bool where
  encode b := if b then [true, false] else []
  decode | [true, false] => some true | [] => some false | _ => none
  decode_encode b := by cases b <;> rfl

private theorem gen_mass (pk : Bool) : toy.gen (pk, !pk) = (2 : ℝ≥0∞)⁻¹ := by
  cases pk <;> simp [toy, PMF.map_apply, tsum_fintype]

private theorem enc_mass (pk b r : Bool) : toy.enc pk b (pk, b, r) = (2 : ℝ≥0∞)⁻¹ := by
  cases r <;> simp [toy, PMF.map_apply, tsum_fintype]

private theorem gen_supported (pk : Bool) : (pk, !pk) ∈ toy.gen.support := by
  rw [PMF.mem_support_iff, gen_mass]
  simp

private theorem enc_supported (pk b r : Bool) : (pk, b, r) ∈ (toy.enc pk b).support := by
  rw [PMF.mem_support_iff, enc_mass]
  simp

-- With no links, the specified key pair occurs with probability one half, not one.
example : acyclicKeyChain toy secretCode 0 (![(false, true)], Fin.elim0) = (2 : ℝ≥0∞)⁻¹ := by
  rw [show (Fin.elim0 : Fin 0 → List ToyCipher) = fun i => List.ofFn (Fin.elim0 i) from
    Subsingleton.elim _ _, acyclicKeyChain_apply]
  simp only [Fin.prod_univ_zero, Fin.prod_univ_succ, mul_one]
  exact gen_mass false

-- Vacuous validity does not license a key pair outside generation's support.
example : ValidAcyclicKeyChain toy secretCode ![(false, false)] Fin.elim0 ∧
    (![(false, false)], Fin.elim0) ∉ (acyclicKeyChain toy secretCode 0).support := by
  refine ⟨(validAcyclicKeyChain_iff ..).mpr (fun i => i.elim0), ?_⟩
  intro h
  have hk := ((mem_support_acyclicKeyChain_iff ..).mp h).1 0
  obtain ⟨b, _, hb⟩ := (PMF.mem_support_map_iff ..).mp hk
  cases b <;> cases hb

private def emptySourceKeys : Fin 2 → Bool × Bool := ![(true, false), (false, true)]

-- Two independent draws give four equally likely pairs of pairs, including unequal keys.
-- This source key has an empty code, so its link uses no encryption coins.
example : acyclicKeyChain toy secretCode 1 (emptySourceKeys, ![[]]) = (4 : ℝ≥0∞)⁻¹ := by
  let ct (i : Fin 1) : Fin (secretCode.encode (emptySourceKeys i.castSucc).2).length → ToyCipher :=
    by
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact Fin.elim0
  have hl : (![[]] : Fin 1 → List ToyCipher) = fun i => List.ofFn (ct i) := by
    funext i
    fin_cases i
    rfl
  rw [hl, acyclicKeyChain_apply, Fin.prod_univ_succ, Fin.prod_univ_one, Fin.prod_univ_one]
  change toy.gen (true, false) * toy.gen (false, true) * (∏ _ : Fin 0, (0 : ℝ≥0∞)) = _
  rw [Fin.prod_univ_zero, mul_one, show toy.gen (true, false) = _ from gen_mass true,
    show toy.gen (false, true) = _ from gen_mass false]
  rw [← ENNReal.mul_inv] <;> norm_num

private def keys : Fin 3 → Bool × Bool := ![(false, true), (false, true), (true, false)]

private def links : Fin 2 → List ToyCipher :=
  ![[(false, true, true), (false, false, false)], [(true, true, false), (true, false, true)]]

-- Three independent key coins and four independent encryption coins: one specified
-- outcome has mass 1/128. The tag pattern also tests independence across links.
example : acyclicKeyChain toy secretCode 2 (keys, links) = (128 : ℝ≥0∞)⁻¹ := by
  let ct (i : Fin 2) : Fin (secretCode.encode (keys i.castSucc).2).length → ToyCipher :=
    fun j => (i.val == 1, j.val == 0, i.val == j.val)
  have hlinks : links = fun i => List.ofFn (ct i) := by
    funext i
    fin_cases i <;> rfl
  have hk (i : Fin 3) : toy.gen (keys i) = (2 : ℝ≥0∞)⁻¹ := by
    fin_cases i
    · exact gen_mass false
    · exact gen_mass false
    · exact gen_mass true
  have hwidth (i : Fin 2) : (secretCode.encode (keys i.castSucc).2).length = 2 := by
    fin_cases i <;> rfl
  have hc (i : Fin 2) (j : Fin (secretCode.encode (keys i.castSucc).2).length) :
      toy.enc (keys i.succ).1 ((secretCode.encode (keys i.castSucc).2).get j) (ct i j) =
        (2 : ℝ≥0∞)⁻¹ := by
    fin_cases i <;> (change Fin 2 at j; fin_cases j <;> exact enc_mass _ _ _)
  rw [hlinks, acyclicKeyChain_apply]
  simp only [hk, hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hwidth]
  norm_num [pow_succ, ← ENNReal.mul_inv]

-- The public chain keeps the public keys in their original order and both ordered links.
example : (![false, false, true], links) ∈ (publicAcyclicKeyChain toy secretCode 2).support := by
  apply (mem_support_publicAcyclicKeyChain_iff ..).mpr
  refine ⟨![true, true, false], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact gen_supported false
    · exact gen_supported false
    · exact gen_supported true
  · apply (validAcyclicKeyChain_iff ..).mpr
    intro i
    fin_cases i
    · exact .cons (enc_supported false true true) (.cons (enc_supported false false false) .nil)
    · exact .cons (enc_supported true true false) (.cons (enc_supported true false true) .nil)

private noncomputable def independentKeys : PKEScheme Bool Bool Bool ToyCipher :=
  { toy with gen := Cslib.Probability.PMF.uniformOfFintype (Bool × Bool) }

-- At depth zero each of the two public outcomes collects two distinct secret completions
-- of mass 1/4. Checking both masses rules out changing the weights but keeping the support.
example (pk : Bool) :
    publicAcyclicKeyChain independentKeys secretCode 0 (![pk], Fin.elim0) = (2 : ℝ≥0∞)⁻¹ := by
  have h (sks : Fin 1 → Bool) :
      acyclicKeyChain independentKeys secretCode 0 (fun i => (![pk] i, sks i), Fin.elim0) =
        (4 : ℝ≥0∞)⁻¹ := by
    rw [show (Fin.elim0 : Fin 0 → List ToyCipher) = fun i => List.ofFn (Fin.elim0 i) from
      Subsingleton.elim _ _, acyclicKeyChain_apply]
    simp [independentKeys, Fintype.card_prod]
  rw [publicAcyclicKeyChain_apply]
  simp_rw [h]
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.tsum_eq (fun _ => (4 : ℝ≥0∞)⁻¹), tsum_fintype,
    Fintype.sum_bool]
  have hquarter : (2 : ℝ≥0∞)⁻¹ / 2 = 4⁻¹ := by
    rw [div_eq_mul_inv, ← ENNReal.mul_inv] <;> norm_num
  simpa only [hquarter] using ENNReal.add_halves ((2 : ℝ≥0∞)⁻¹)

-- The first ciphertext of the last link is under its own public key instead of the next.
example : ¬ ValidAcyclicKeyChain toy secretCode keys
    ![links 0, [(false, true, false), (true, false, true)]] := by
  intro h
  have hlink := (validAcyclicKeyChain_iff ..).mp h 1
  have hbad : (false, true, false) ∈ (toy.enc true true).support := by
    exact hlink.get (i := 0) (by decide) (by decide)
  obtain ⟨r, _, hr⟩ := (PMF.mem_support_map_iff ..).mp hbad
  cases hr

-- A prefix of a supported encryption is not an encryption of the whole word.
example : (keys, ![[(false, true, true)], links 1]) ∉ (acyclicKeyChain toy secretCode 2).support := by
  intro h
  have hv := ((mem_support_acyclicKeyChain_iff ..).mp h).2
  have hlen : (2 : ℕ) = 1 := ((validAcyclicKeyChain_iff ..).mp hv 0).length_eq
  exact (by decide : (2 : ℕ) ≠ 1) hlen

-- A client can validate a joint sample without knowing the sampler's implementation.
example {PK SK C : Type*} (S : PKEScheme Bool PK SK C) (code : Encoding SK Bool)
    {L : ℕ} (keys : Fin (L + 1) → PK × SK) (cs : Fin L → List C)
    (h : (keys, cs) ∈ (acyclicKeyChain S code L).support) (i : Fin L) :
    (cs i).length = (code.encode (keys i.castSucc).2).length :=
  ((validAcyclicKeyChain_iff ..).mp ((mem_support_acyclicKeyChain_iff ..).mp h).2 i).length_eq.symm

end Cslib.Crypto.HomomorphicTests
