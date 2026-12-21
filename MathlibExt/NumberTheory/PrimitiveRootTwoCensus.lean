/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic

namespace MetaMathlibExt

private def passes (p a : ℕ) : Bool :=
  decide (Mathlib.Tactic.Primality.powMod a (p-1) p=1) &&
    (p-1).primeFactorsList.all (fun q ↦ decide (Mathlib.Tactic.Primality.powMod a ((p-1)/q) p≠1))

private lemma criterion (p a : ℕ) (hp : 2 ≤ p) :
    passes p a ↔ orderOf (a : ZMod p) = p-1 := by
  have npos : 0 < p-1 := by omega
  have test (k : ℕ) : a^k%p=1 ↔ (a:ZMod p)^k=1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one (R:=ZMod p), ZMod.natCast_eq_natCast_iff, Nat.ModEq]
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)]
  simp only [passes,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    Mathlib.Tactic.Primality.powMod_def]
  constructor
  · rintro ⟨h,H⟩; apply orderOf_eq_of_pow_and_pow_div_prime ((test _).mp h)
    intro q hq hd
    exact fun e ↦ H q ((Nat.mem_primeFactorsList_iff_dvd npos.ne' hq).mpr hd) ((test _).mpr e)
  · intro e; refine ⟨(test _).mpr (e ▸ pow_orderOf_eq_one (a:ZMod p)),?_⟩
    intro q hq h; have pr := Nat.prime_of_mem_primeFactorsList hq
    have dv := Nat.dvd_of_mem_primeFactorsList hq
    have d := orderOf_dvd_of_pow_eq_one ((test _).mp h); rw [e] at d
    exact (Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd npos dv) pr.pos)
      (Nat.div_lt_self npos pr.one_lt)) d

private lemma countPrimes : ((Finset.range 1000).filter Nat.Prime).card=168 := by decide +kernel
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks the modular-order test for every prime below one thousand.
private lemma countGens : ((Finset.range 1000).filter (fun p ↦ p.Prime ∧ passes p 2)).card=67 := by
  decide +kernel
private lemma test37 : passes 36721 37 := by decide +kernel
private lemma noSmall : ∀ i : Fin 37, (0 : ℕ) < i.val → passes 36721 i.val = false := by
  decide +kernel

/-- **The order of two below one thousand and the least generator modulo 36721.**
Of the 168 primes less than one thousand, exactly 67 have two as a primitive root. In the
prime field of order 36721, thirty-seven generates the multiplicative group, whereas no
smaller positive integer does.

Source: posed as an exercise in William Stein, *Elementary Number Theory: Primes,
Congruences, and Secrets*, §2.6, Exercises 2.32–2.33, p. 47,
<https://wstein.org/ent/ent.pdf#page=54>. The counts and the witness modulus are derived. -/
public theorem primitive_root_two_census_and_least_generator_thirty_seven :
    ((Finset.range 1000).filter Nat.Prime).card = 168 ∧
    ((Finset.range 1000).filter (fun p ↦ p.Prime ∧ orderOf (2 : ZMod p)=p-1)).card=67 ∧
    Nat.Prime 36721 ∧ orderOf (37 : ZMod 36721)=36720 ∧
    ∀ a : ℕ, 0<a → a<37 → orderOf (a : ZMod 36721)≠36720 := by
  have transform : (Finset.range 1000).filter (fun p ↦ p.Prime ∧ orderOf (2:ZMod p)=p-1) =
      (Finset.range 1000).filter (fun p ↦ p.Prime ∧ passes p 2) := by
    apply Finset.filter_congr; intro p _; apply and_congr_right; intro h
    exact (criterion p 2 h.two_le).symm
  rw [transform]
  refine ⟨countPrimes,countGens,by norm_num,(criterion 36721 37 (by decide)).mp test37,?_⟩
  intro a ha hb h; have eq := (criterion 36721 a (by decide)).mpr h
  have ne : passes 36721 a = false := noSmall ⟨a,hb⟩ ha
  exact Bool.false_ne_true (ne.symm.trans eq)

end MetaMathlibExt
