/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Primorial
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Irredundant generation by 2, 3 and 5 modulo 28621

## References

Background on primitive roots: Pete L. Clark, *Number Theory: A Contemporary Introduction*
(2018), Chapter 1, §6, pp. 27–29 (not read; unverified).
-/

namespace MetaMathlibExt
namespace ClarkGenerators
open Subgroup Finset
public abbrev K := ZMod 28621
public instance primeLarge : Fact (Nat.Prime 28621) := ⟨by norm_num⟩
public def G : Kˣ := ZMod.unitOfCoprime 13 (by decide)
public def U : Kˣ := ZMod.unitOfCoprime 2 (by decide)
public def V : Kˣ := ZMod.unitOfCoprime 3 (by decide)
public def W : Kˣ := ZMod.unitOfCoprime 5 (by decide)
private lemma cardK : Nat.card Kˣ = 28620 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime primeLarge.out]
private lemma genOrder : orderOf G = 28620 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · apply Units.ext; decide +kernel
  · intro r hr hd; have t := Nat.mem_primeFactors.mpr ⟨hr,hd,(by decide : 28620 ≠ 0)⟩
    exact (by decide +kernel : ∀ r ∈ Nat.primeFactors 28620, G^(28620/r) ≠ 1) r t
private lemma generates : zpowers G = ⊤ := by
  apply Subgroup.eq_top_of_card_eq; rw [Nat.card_zpowers, genOrder, cardK]
private lemma logs : G^4065 = U ∧ G^13390 = V ∧ G^21414 = W := by decide +kernel
private lemma indexPair (a b : ℕ) : (zpowers (G^a) ⊔ zpowers (G^b)).index =
    (a.gcd b).gcd 28620 := by
  rw [← zpow_natCast, ←zpow_natCast G b, Subgroup.zpowers_zpow_sup,
    Subgroup.index_zpowers_zpow generates,
    genOrder]; rfl
private lemma mixed (a b c : ℕ) : orderOf (U^a*V^b*W^c) = 28620 / Nat.gcd 28620
    (4065*a+13390*b+21414*c) := by
  rw [← logs.1, ← logs.2.1, ← logs.2.2, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
    orderOf_pow, genOrder]
private lemma largeTest (a b c : ℕ) : orderOf (U^a*V^b*W^c) = 28620 ↔
    Nat.Coprime (4065*a+13390*b+21414*c) 28620 := by
  rw [mixed, Nat.coprime_comm, Nat.Coprime]; let d := Nat.gcd 28620 (4065*a+13390*b+21414*c)
  change 28620 / d = 28620 ↔ d = 1
  have dv : d ∣ 28620 := Nat.gcd_dvd_left ..
  exact (by decide +kernel : ∀ d ∈ Nat.divisors 28620, 28620 / d = 28620 ↔ d = 1) d
    (Nat.mem_divisors.mpr ⟨dv,by decide⟩)
private lemma witness (n : Fin 13) : ∃ k : Fin 28620, (0 < k.val ∧ (n.val : K)^k.val = 1) ∨
    n.val = 0 := by
  let exps : Fin 13 → ℕ := ![1, 1, 1908, 2862, 954, 4770, 5724, 9540, 636, 1431, 3180, 9540, 1431]
  exact ⟨Fin.ofNat _ (exps n), (by decide +kernel : ∀ n : Fin 13,
    let k := Fin.ofNat 28620 (exps n)
    0 < k.val ∧ (n.val : K)^k.val = 1 ∨ n.val = 0) n⟩
private lemma leastG (n : Fin 13) : orderOf (n.val : K) ≠ 28620 := by
  obtain ⟨k,v|z⟩ := witness n
  · intro h; have H := orderOf_dvd_iff_pow_eq_one.mpr v.2
    rw [h] at H; have := Nat.le_of_dvd v.1 H; omega
  · rw [z]; simp
public abbrev I := Fin 165
public abbrev J := Fin 3
public def primes (i : I) : ℕ := #[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,
    89,97,101,103,107,109,113,
    127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,
    239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,
    367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,
    491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,
    631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,
    769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,
    919,929,937,941,947,953,967,971,977,983,991,997][i.val]!
public def base : J → ℕ := ![2,3,5]
public def ords (i : I) (j : J) : ℕ := ((#[3,6,6,10,5,5,12,3,4,8,16,16,18,18,9,11,11,22,28,28,
    14,5,30,3,36,18,36,20,8,20,14,42,
    42,23,23,46,52,52,52,58,29,29,60,10,30,66,22,22,35,35,5,9,12,72,39,78,39,82,41,82,11,
    88,44,48,48,96,100,100,25,51,34,102,106,53,106,36,27,27,28,112,112,7,126,42,130,65,65,
    68,136,136,138,138,69,148,148,37,15,50,75,52,78,156,162,162,54,83,83,166,172,172,172,
    178,89,89,180,45,15,95,95,19,96,16,192,196,196,196,99,198,33,210,210,35,37,222,222,
    226,113,226,76,57,114,29,232,232,119,119,119,24,120,40,50,125,25,16,256,256,131,131,
    262,268,268,67,135,30,27,92,69,276,70,280,140,94,282,282,292,292,292,102,34,306,155,
    155,155,156,39,8,316,316,316,30,330,165,21,168,112,346,173,346,348,174,174,88,352,352,
    179,179,179,183,122,122,372,186,372,378,378,21,191,191,382,388,388,97,44,198,396,200,
    400,25,204,204,17,418,209,209,420,105,210,43,43,215,72,27,432,73,146,219,442,221,442,
    224,448,14,76,228,152,460,460,115,231,462,462,466,233,466,239,239,239,243,486,54,490,
    49,245,166,166,249,251,251,502,508,508,254,260,520,10,522,58,522,540,135,135,546,14,
    546,556,556,556,562,281,562,284,568,71,114,570,285,144,48,576,586,293,586,148,592,592,
    299,299,299,25,75,12,303,606,606,612,102,612,154,616,616,618,206,309,45,630,35,64,640,
    64,214,214,214,323,323,646,652,652,652,658,329,329,660,22,330,48,168,672,676,676,676,
    22,31,682,230,690,115,700,700,350,708,177,354,359,359,359,121,242,726,244,183,244,246,
    738,123,371,371,742,375,750,375,756,9,756,380,152,38,384,48,128,772,772,772,786,262,
    786,796,796,796,404,808,404,270,810,405,820,820,410,411,822,274,826,413,118,828,207,9,
    419,419,419,852,142,284,428,856,856,858,858,429,431,431,862,876,438,876,55,880,440,
    882,126,126,443,443,886,906,906,906,91,455,455,153,306,459,464,928,232,117,234,936,
    940,940,235,946,473,946,68,952,952,483,322,966,194,485,485,488,976,976,491,491,982,
    495,330,495,332,166,332] : Array ℕ).getD (3*i.val+j.val) 0)
public instance primeFact (i : I) : Fact (primes i).Prime := ⟨(by decide +kernel : ∀ i : I,
    (primes i).Prime) i⟩
public abbrev F (i : I) := ZMod (primes i)
public def unit (i : I) (j : J) : (F i)ˣ := ZMod.unitOfCoprime (base j)
  ((by decide +kernel : ∀ (i : I) (j : J), (base j).Coprime (primes i)) i j)
set_option maxRecDepth 10000 in
-- Verify orders of the three units across the finite prime family.
set_option maxHeartbeats 1200000 in
-- Check the finite family with the exact residue modulus for each prime.
private lemma certified (i : I) (j : J) : orderOf (unit i j) = ords i j := by
  have h := (by decide +kernel : ∀ (i : I) (j : J), let d := ords i j
    d ≠ 0 ∧ (base j : F i)^d = 1 ∧ ∀ q ∈ d.primeFactors, (base j : F i)^(d/q) ≠ 1) i j
  rw [←orderOf_units]; change orderOf (base j : F i) = ords i j
  apply orderOf_eq_of_pow_and_pow_div_prime h.2.1; intro q hq dv
  exact h.2.2 q (Nat.mem_primeFactors.mpr ⟨hq,dv,h.1⟩)
private lemma joinCard {T : Type*} [CommGroup T] [Finite T] [IsCyclic T] (H J : Subgroup T) :
    Nat.card ↥(H ⊔ J) = Nat.lcm (Nat.card H) (Nat.card J) := by
  let d := Nat.lcm (Nat.card H) (Nat.card J)
  apply Nat.dvd_antisymm _ (Nat.lcm_dvd (IsCyclic.subgroup_le_iff_card_dvd.mp le_sup_left)
    (IsCyclic.subgroup_le_iff_card_dvd.mp le_sup_right))
  rw [←IsCyclic.exponent_eq_card]; apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro x; obtain ⟨y,hy,z,hz,eq⟩ := Subgroup.mem_sup.mp x.property
  apply Subtype.ext; change x.val ^ d = 1
  have killed (H : Subgroup T) (v : T) (hv : v ∈ H) (dv : Nat.card H ∣ d) : v^d = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp; rw [Subgroup.orderOf_coe (⟨v,hv⟩ : H)]
    exact (orderOf_dvd_natCard (⟨v,hv⟩ : H)).trans dv
  rw [←eq, mul_pow, killed H y hy (Nat.dvd_lcm_left ..), killed J z hz (Nat.dvd_lcm_right ..),
    one_mul]
public noncomputable def pair (i : I) (j k : J) := zpowers (unit i j) ⊔ zpowers (unit i k)
public noncomputable def triple (i : I) := pair i 0 1 ⊔ zpowers (unit i 2)
public def pairSize (i : I) (j k : J) := Nat.lcm (ords i j) (ords i k)
public def tripleSize (i : I) := Nat.lcm (pairSize i 0 1) (ords i 2)
set_option maxRecDepth 10000 in
-- Identify the sizes of subgroups in each cyclic unit group.
set_option maxHeartbeats 1200000 in
-- Check the finite family with the exact residue modulus for each prime.
private lemma sizes (i : I) : (∀ j k : J, Nat.card (pair i j k) = pairSize i j k) ∧
    Nat.card (triple i) = tripleSize i := by
  have p (j k : J) : Nat.card (pair i j k) = pairSize i j k := by
    unfold pair pairSize; rw [joinCard, Nat.card_zpowers, Nat.card_zpowers, certified, certified]
  exact ⟨p,by unfold triple tripleSize; rw [joinCard, p, Nat.card_zpowers, certified]⟩
public def classOf (i : I) := if ∃ j : J, ords i j = primes i-1 then 1 else
  if ∃ j k : J, pairSize i j k = primes i-1 then 2 else 0
public def missed : Finset ℕ := {71,191,239,241,311,359,409,431,479,599,601,643,719,769,839,911,997}
private def fastPrime (n : ℕ) : Bool :=
  if n ≤ 32 then decide n.Prime else decide (n.Coprime 200560490130)
private lemma prime_iff (n : ℕ) (bd : n ≤ 997) : fastPrime n = true ↔ n.Prime := by
  unfold fastPrime; split
  · simp
  · rename_i hn
    rw [decide_eq_true_eq, ← (show primorial 32 = 200560490130 by decide +kernel)]
    constructor
    · intro co; by_contra np
      have mp := Nat.minFac_prime (show n ≠ 1 by omega)
      have sq := Nat.minFac_sq_le_self (by omega : 0 < n) np
      have sm : n.minFac ≤ 32 := by nlinarith
      exact mp.ne_one (Nat.eq_one_of_dvd_coprimes co (Nat.minFac_dvd n)
        (mp.dvd_primorial_iff.mpr sm))
    · intro hp; exact hp.coprime_iff_not_dvd.mpr (fun dv => hn (hp.dvd_primorial_iff.mp dv))
private def enumerate (p : ℕ) := ((#[0,0,0,0,0,0,0,0,0,0,0,1,0,2,0,0,0,3,0,4,0,0,0,5,0,0,0,0,
    0,6,0,7,0,0,0,0,0,8,0,0,0,9,0,
    10,0,0,0,11,0,0,0,0,0,12,0,0,0,0,0,13,0,14,0,0,0,0,0,15,0,0,0,16,0,17,0,0,0,0,0,18,0,
    0,0,19,0,0,0,0,0,20,0,0,0,0,0,0,0,21,0,0,0,22,0,23,0,0,0,24,0,25,0,0,0,26,0,0,0,0,0,0,
    0,0,0,0,0,0,0,27,0,0,0,28,0,0,0,0,0,29,0,30,0,0,0,0,0,0,0,0,0,31,0,32,0,0,0,0,0,33,0,
    0,0,0,0,34,0,0,0,35,0,0,0,0,0,36,0,0,0,0,0,37,0,38,0,0,0,0,0,0,0,0,0,39,0,40,0,0,0,41,
    0,42,0,0,0,0,0,0,0,0,0,0,0,43,0,0,0,0,0,0,0,0,0,0,0,44,0,0,0,45,0,46,0,0,0,47,0,0,0,0,
    0,48,0,49,0,0,0,0,0,0,0,0,0,50,0,0,0,0,0,51,0,0,0,0,0,52,0,0,0,0,0,53,0,54,0,0,0,0,0,
    55,0,0,0,56,0,57,0,0,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0,0,0,59,0,0,0,60,0,61,0,0,
    0,62,0,0,0,0,0,0,0,0,0,0,0,0,0,63,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,65,0,66,0,0,0,67,0,0,
    0,0,0,68,0,0,0,0,0,0,0,69,0,0,0,0,0,70,0,0,0,0,0,71,0,0,0,72,0,0,0,0,0,73,0,0,0,0,0,0,
    0,74,0,0,0,75,0,0,0,0,0,0,0,76,0,0,0,0,0,0,0,0,0,77,0,78,0,0,0,0,0,0,0,0,0,79,0,80,0,
    0,0,0,0,81,0,0,0,82,0,0,0,0,0,83,0,0,0,0,0,0,0,84,0,0,0,85,0,86,0,0,0,87,0,0,0,0,0,0,
    0,0,0,0,0,88,0,0,0,0,0,0,0,89,0,0,0,90,0,0,0,0,0,0,0,91,0,0,0,92,0,0,0,0,0,93,0,0,0,0,
    0,0,0,0,0,0,0,94,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,96,0,0,0,0,0,97,0,0,0,0,0,0,0,
    0,0,98,0,0,0,0,0,99,0,0,0,0,0,100,0,101,0,0,0,0,0,102,0,0,0,0,0,0,0,0,0,103,0,0,0,0,0,
    104,0,0,0,0,0,105,0,106,0,0,0,0,0,107,0,0,0,0,0,108,0,0,0,109,0,110,0,0,0,0,0,0,0,0,0,
    0,0,111,0,0,0,0,0,0,0,0,0,112,0,113,0,0,0,114,0,0,0,0,0,115,0,0,0,0,0,116,0,117,0,0,0,
    0,0,0,0,0,0,0,0,118,0,0,0,119,0,0,0,0,0,120,0,0,0,0,0,0,0,121,0,0,0,0,0,0,0,0,0,122,0,
    0,0,0,0,0,0,123,0,0,0,0,0,0,0,0,0,124,0,0,0,0,0,0,0,125,0,0,0,0,0,126,0,0,0,0,0,127,0,
    0,0,128,0,0,0,0,0,0,0,129,0,0,0,0,0,130,0,0,0,131,0,0,0,0,0,0,0,132,0,0,0,133,0,0,0,0,
    0,0,0,0,0,0,0,0,0,134,0,0,0,0,0,0,0,0,0,135,0,0,0,0,0,0,0,0,0,0,0,136,0,137,0,0,0,0,0,
    0,0,0,0,138,0,139,0,0,0,140,0,141,0,0,0,0,0,0,0,0,0,142,0,0,0,0,0,0,0,0,0,0,0,0,0,143,
    0,0,0,144,0,145,0,0,0,146,0,0,0,0,0,0,0,0,0,0,0,0,0,147,0,0,0,148,0,149,0,0,0,150,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,151,0,0,0,152,0,0,0,0,0,0,0,153,0,0,0,0,0,0,0,0,0,
    154,0,0,0,0,0,0,0,155,0,0,0,156,0,0,0,0,0,157,0,0,0,0,0,158,0,0,0,0,0,0,0,0,0,0,0,0,0,
    159,0,0,0,160,0,0,0,0,0,161,0,0,0,0,0,162,0,0,0,0,0,0,0,163,0,0,0,0,0,164] : Array ℕ).getD p 0)
set_option maxRecDepth 10000 in
-- Check every prime in the stated interval against the finite family.
set_option maxHeartbeats 1200000 in
-- Check the finite family with the exact residue modulus for each prime.
private lemma covers (p : ℕ) (hp : p.Prime) (lo : 7 ≤ p) (hi : p ≤ 997) : ∃! i : I,
    primes i = p := by
  let i := Fin.ofNat 165 (enumerate p)
  have z := (by decide +kernel : ∀ t : Fin 998, fastPrime t.val = true → 7 ≤ t.val → primes
    (Fin.ofNat 165 (enumerate t.val)) = t.val) ⟨p,by omega⟩ ((prime_iff _ hi).mpr hp) lo
  have inj : Function.Injective primes := ((Fin.strictMono_iff_lt_succ.mpr
    (by decide +kernel : ∀ i : Fin 164, primes i.castSucc < primes i.succ))).injective
  exact ⟨i,z,fun v h => inj (h.trans z.symm)⟩
end ClarkGenerators
open ClarkGenerators Subgroup Finset

set_option maxHeartbeats 1400000 in
-- Check the subgroup indices for all 165 primes and the finite exponent cube.
set_option maxRecDepth 10000 in
-- Normalize the dependent unit groups at each modulus.
/-- **Irredundant generation by 2, 3 and 5 modulo 28621.**
Modulo the prime 28621, the least positive primitive root is 13. The residues 2, 3 and 5
are its powers $4065,13390,21414$, with orders $1908,2862,4770$. The pairs $\{2,3\}$, $\{2,5\}$
and $\{3,5\}$ generate subgroups of indices 5, 3 and 2, but 30 has order 28620. For natural
numbers $a,b,c$, the product $2^a3^b5^c$ generates precisely when $4065a+13390b+21414c$ is
coprime to 28620, as happens 272 times for $0\le a,b,c\le10$.

Fix a sequence $p_0,\dots,p_{164}$ of natural numbers in which every prime from 7 through 997
occurs exactly once. For each $i$, the theorem gives the orders of 2, 3 and 5 modulo $p_i$
and the sizes of the subgroups generated by each pair of them and by all three. Some single
base has order $p_i-1$ for exactly 131 indices $i$; for exactly 17 indices no single base
does but some pair generates a subgroup of order $p_i-1$; for the remaining 17 indices
neither happens. The subgroup generated by 2, 3 and 5 modulo $p_i$ has index 3 when $p_i$ is
643 or 997, index 2 when $p_i$ is one of 71, 191, 239, 241, 311, 359, 409, 431, 479, 599,
601, 719, 769, 839 and 911, and index 1 otherwise.

Source: derived here. -/
public theorem irredundant_generation_by_2_3_and_5_modulo_28621 :
    zpowers G = ⊤ ∧ orderOf G = 28620 ∧ (∀ n : Fin 13, orderOf (n.val : K) ≠ 28620) ∧
    (G^4065 = U ∧ G^13390 = V ∧ G^21414 = W) ∧
    (orderOf U, orderOf V, orderOf W) = (1908,2862,4770) ∧
    ((zpowers U ⊔ zpowers V).index,(zpowers U ⊔ zpowers W).index,(zpowers V ⊔ zpowers W).index) =
      (5,3,2) ∧ orderOf (U*V*W) = 28620 ∧
    (∀ a b c : ℕ, orderOf (U^a*V^b*W^c) = 28620 ↔ Nat.Coprime (4065*a+13390*b+21414*c) 28620) ∧
    Nat.card {v : Fin 11 × Fin 11 × Fin 11 // orderOf (U^v.1.val*V^v.2.1.val*W^v.2.2.val) =
      28620} = 272 ∧
    (∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 997 → ∃! i : I, primes i = p) ∧
    (∀ i : I, (∀ j : J, orderOf (unit i j) = ords i j) ∧
      (∀ j k : J, Nat.card (pair i j k) = pairSize i j k) ∧ Nat.card (triple i) = tripleSize i ∧
      ((triple i).index = if primes i ∈ missed then (if primes i = 643 ∨ primes i = 997 then
        3 else 2) else 1)) ∧
    (univ.filter (fun i : I => classOf i = 1)).card = 131 ∧
    (univ.filter (fun i : I => classOf i = 2)).card = 17 ∧
    (univ.filter (fun i : I => classOf i = 0)).card = 17 := by
  refine ⟨generates,genOrder,leastG,logs,?_,?_,?_,largeTest,?_,covers,?_,by decide +kernel,
    by decide +kernel,by decide +kernel⟩
  · rw [←logs.1,←logs.2.1,←logs.2.2,orderOf_pow,orderOf_pow,orderOf_pow,genOrder]; decide
  · rw [←logs.1,←logs.2.1,←logs.2.2,indexPair,indexPair,indexPair]; decide
  · simpa using (largeTest 1 1 1).mpr (by decide)
  · let p := fun v : Fin 11 × Fin 11 × Fin 11 =>
      Nat.Coprime (4065*v.1.val+13390*v.2.1.val+21414*v.2.2.val) 28620
    let e := (Equiv.refl (Fin 11 × Fin 11 × Fin 11)).subtypeEquiv
      (p := fun v => orderOf (U^v.1.val*V^v.2.1.val*W^v.2.2.val) = 28620) (q :=
        p) (fun v => largeTest ..)
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype]; decide +kernel
  · intro i; refine ⟨certified i,(sizes i).1,(sizes i).2,?_⟩
    have h := (triple i).index_mul_card
    rw [(sizes i).2,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime
      (primeFact i).out] at h
    have z := (by decide +kernel : ∀ i : I, (if primes i ∈ missed then (if primes i = 643 ∨
      primes i = 997 then 3 else 2) else 1)*tripleSize i = primes i-1) i
    have pos := (by decide +kernel : ∀ i : I, 0 < tripleSize i) i
    exact Nat.eq_of_mul_eq_mul_right pos (h.trans z.symm)
end MetaMathlibExt
