/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.JacobiAgreementCoprimeLift
import Mathlib.Data.Nat.ChineseRemainder
import MathlibExt.NumberTheory.JacobiAgreementChineseRemainder
import MathlibExt.NumberTheory.JacobiKernelLift
import MathlibExt.NumberTheory.UnitWeightedZeroSumPrimePower
import MathlibExt.NumberTheory.UnitSquareThreeSumset

/-!
# Weighted zero sums for the Jacobi–Legendre weights

For a squarefree modulus whose prime divisors are at least seven, this module proves
that every term admits a Jacobi–Legendre agreement weight making the full sum zero,
provided every prime divisor has at least two coprime terms and either at most one
term is a unit modulo the complementary factor or some prime of that factor has
at least three coprime terms. Unit-weighted sums are combined by Chinese remaindering.
The first case normalizes the possible unit term and adjusts the other weights
where their terms vanish; the second prescribes square classes at a prime with
three coprime terms. The resulting Jacobi-one weights on the complementary factor
are lifted together with cancelling unit weights on the distinguished prime.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7
(arXiv:2111.14477).
-/

namespace MetaMathlibExt

@[expose] public section

private theorem coprime_reduction (n d p : ℕ) [NeZero n] [NeZero d] (hd : d ∣ n) (hp : p ∣ d)
    (x : ZMod n) :
    Nat.Coprime (ZMod.castHom hd (ZMod d) x).val p ↔ Nat.Coprime x.val p := by
  have h : (ZMod.castHom hd (ZMod d) x).val ≡ x.val [MOD d] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [ZMod.natCast_zmod_val, ZMod.castHom_apply, ZMod.cast_eq_val]
  change Nat.gcd _ p = 1 ↔ Nat.gcd _ p = 1
  rw [(h.of_dvd hp).gcd_eq]

private theorem unit_cancel_prime (p k : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (x : Fin k → ZMod p)
    (h2 : 2 ≤ (Finset.univ.filter fun i => Nat.Coprime (x i).val p).card) :
    ∃ a : Fin k → ZMod p, (∀ i, IsUnit (a i)) ∧ ∑ i, a i * x i = 0 := by
  let e := ZMod.ringEquivCongr (pow_one p)
  obtain ⟨a, ha, hs⟩ := unit_weighted_zero_sum_prime_power p 1 k hp (by omega)
    (fun i => ZMod.ringEquivCongr (pow_one p).symm (x i))
    (by simpa only [ZMod.ringEquivCongr_val] using h2)
  exact ⟨fun i => e (a i), fun i => (ha i).map e.toRingHom,
    by simpa only [map_sum, map_mul, map_zero, e,
      ZMod.ringEquivCongr_ringEquivCongr_apply, ZMod.ringEquivCongr_refl_apply]
      using congrArg e hs⟩

private theorem zero_of_prime_reductions (n : ℕ) (hsf : Squarefree n) (z : ZMod n)
    (hz : ∀ p (hp : p ∈ n.primeFactors),
      ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) z = 0) : z = 0 := by
  have : NeZero n := ⟨hsf.ne_zero⟩
  have hd : (∏ p ∈ n.primeFactors, p) ∣ z.val := by
    apply Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
    intro p hp
    have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
    apply (ZMod.natCast_eq_zero_iff z.val p).mp
    simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using hz p hp
  have hd' : n ∣ z.val := by simpa only [Nat.prod_primeFactors_of_squarefree hsf] using hd
  simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff z.val n).mpr hd'

private theorem unit_cancel (n k : ℕ) (hsf : Squarefree n)
    (h7 : ∀ p ∈ n.primeFactors, 7 ≤ p) (x : Fin k → ZMod n)
    (h2 : ∀ p ∈ n.primeFactors,
      2 ≤ (Finset.univ.filter fun i => Nat.Coprime (x i).val p).card) :
    ∃ a : Fin k → ZMod n, (∀ i, IsUnit (a i)) ∧ ∑ i, a i * x i = 0 := by
  classical
  have : NeZero n := ⟨hsf.ne_zero⟩
  have local_sum (p : ℕ) (hp : p ∈ n.primeFactors) :
      ∃ a : Fin k → ZMod p, (∀ i, IsUnit (a i)) ∧
        ∑ i, a i * ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) (x i) = 0 := by
    have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
    apply unit_cancel_prime p k (Nat.prime_of_mem_primeFactors hp) (h7 p hp)
    simpa only [coprime_reduction n p p _ dvd_rfl] using h2 p hp
  choose! b hb hs using local_sum
  let c (i : Fin k) := Nat.chineseRemainderOfFinset (fun p => (b p i).val) id
    n.primeFactors (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun p hp q hq hpq => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
  let a (i : Fin k) : ZMod n := (c i : ℕ)
  have ha (p : ℕ) (hp : p ∈ n.primeFactors) (i : Fin k) :
      ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) (a i) = b p i := by
    have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
    change ZMod.castHom _ (ZMod p) ((c i : ℕ) : ZMod n) = b p i
    rw [map_natCast, (ZMod.natCast_eq_natCast_iff ..).mpr ((c i).property p hp),
      ZMod.natCast_zmod_val]
  refine ⟨a, fun i => (ZMod.isUnit_iff_coprime (c i : ℕ) n).mpr ?_, ?_⟩
  · apply Nat.coprime_of_dvd
    intro p hp hpc hpn
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpn, hsf.ne_zero⟩
    have hcop : Nat.Coprime (c i : ℕ) p := ((c i).property p hmem).gcd_eq.trans
      (by simpa only [id_eq, IsUnit.unit_spec, Nat.coprime_iff_gcd_eq_one]
        using ZMod.val_coe_unit_coprime (hb p hmem i).unit)
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpc (dvd_refl p))
  · apply zero_of_prime_reductions n hsf
    intro p hp
    simpa only [map_sum, map_mul, ha p hp] using hs p hp

private theorem adjust_nonunit (n : ℕ) (hsf : Squarefree n) (hn : Odd n)
    (x w : ZMod n) (hx : ¬ IsUnit x) (hw : IsUnit w) :
    ∃ a ∈ jacobiOneSet n, a * x = w * x := by
  have : NeZero n := ⟨hsf.ne_zero⟩
  have hxc : ¬ Nat.Coprime x.val n := by
    rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  obtain ⟨p, hp, hpx, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hxc
  let m := n / p
  have hm : p * m = n := Nat.mul_div_cancel' hpn
  have hcop : Nat.Coprime p m := Nat.coprime_of_squarefree_mul (hm.symm ▸ hsf)
  have hns : ¬ IsSquare p := hp.prime.irreducible.not_isSquare
  let e := ZMod.ringEquivCongr hm
  let f := ZMod.castHom (Nat.div_dvd_of_dvd hpn) (ZMod m)
  obtain ⟨a₀, ha₀, hred⟩ := units_subset_image_jacobi_kernel p m (hm.symm ▸ hn)
    hns hcop (f w) (hw.map f)
  let a := e a₀
  have ha : a ∈ jacobiOneSet n := by
    apply mem_jacobiOneSet_iff.mpr
    refine ⟨ha₀.1.map e.toRingHom, ?_⟩
    simpa only [a, e, ZMod.ringEquivCongr_val, hm] using ha₀.2
  have hcomp : f.comp e.toRingHom = ZMod.castHom (dvd_mul_left m p) (ZMod m) :=
    Subsingleton.elim _ _
  have hared : f a = f w := by
    change (f.comp e.toRingHom) a₀ = f w
    rw [hcomp, hred]
  have hzero : (a - w) * x = 0 := by
    apply zero_of_prime_reductions n hsf
    intro q hq
    have : NeZero q := ⟨(Nat.prime_of_mem_primeFactors hq).ne_zero⟩
    let g := ZMod.castHom (Nat.dvd_of_mem_primeFactors hq) (ZMod q)
    change g ((a - w) * x) = 0
    rw [map_mul, map_sub]
    by_cases hqp : q = p
    · subst q
      have hgx : g x = 0 := by
        change ZMod.cast x = (0 : ZMod p)
        rw [ZMod.cast_eq_val]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr hpx
      rw [hgx, mul_zero]
    · have hqm : q ∣ m := ((Nat.prime_of_mem_primeFactors hq).dvd_mul.mp
        (hm.symm ▸ Nat.dvd_of_mem_primeFactors hq)).resolve_left
        (fun h => hqp ((Nat.prime_dvd_prime_iff_eq
          (Nat.prime_of_mem_primeFactors hq) hp).mp h))
      have hgf : (ZMod.castHom hqm (ZMod q)).comp f = g := Subsingleton.elim _ _
      have heq : g a = g w := by
        rw [← hgf]
        exact congrArg (ZMod.castHom hqm (ZMod q)) hared
      rw [heq, sub_self, zero_mul]
  exact ⟨a, ha, sub_eq_zero.mp (by simpa only [sub_mul] using hzero)⟩

open Classical in
private theorem jacobi_cancel_few (n k : ℕ) (hsf : Squarefree n) (hn : Odd n)
    (h7 : ∀ p ∈ n.primeFactors, 7 ≤ p) (x : Fin k → ZMod n)
    (h2 : ∀ p ∈ n.primeFactors,
      2 ≤ (Finset.univ.filter fun i => Nat.Coprime (x i).val p).card)
    (hfew : (Finset.univ.filter fun i => IsUnit (x i)).card ≤ 1) :
    HasWeightedZeroSum (jacobiOneSet n) x := by
  classical
  have : NeZero n := ⟨hsf.ne_zero⟩
  obtain ⟨w, hw, hs⟩ := unit_cancel n k hsf h7 x h2
  obtain ⟨t, ht, htw⟩ : ∃ t : ZMod n, IsUnit t ∧
      ∀ i, IsUnit (x i) → t * w i = 1 := by
    by_cases h : ∃ j, IsUnit (x j)
    · obtain ⟨j, hj⟩ := h
      let u := (hw j).unit
      refine ⟨↑u⁻¹, u⁻¹.isUnit, fun i hi => ?_⟩
      have hij : i = j := Finset.card_le_one.mp hfew
        i (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi)
        j (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj)
      subst i
      rw [← (hw j).unit_spec, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    · exact ⟨1, isUnit_one, fun i hi => False.elim (h ⟨i, hi⟩)⟩
  have one_mem : (1 : ZMod n) ∈ jacobiOneSet n := by
    apply mem_jacobiOneSet_iff.mpr
    refine ⟨isUnit_one, ?_⟩
    have h : (1 : ZMod n).val ≡ 1 [MOD n] := by
      rw [← Nat.cast_one (R := ZMod n), ZMod.val_natCast]
      exact Nat.mod_mod _ _
    exact (jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr h)).trans (jacobiSym.one_left n)
  have lift (i : Fin k) : ∃ a ∈ jacobiOneSet n, a * x i = (t * w i) * x i := by
    by_cases hi : IsUnit (x i)
    · exact ⟨1, one_mem, by rw [htw i hi]⟩
    · exact adjust_nonunit n hsf hn (x i) (t * w i) hi (ht.mul (hw i))
  choose a ha heq using lift
  refine ⟨a, ha, ?_⟩
  calc
    ∑ i, a i * x i = ∑ i, t * (w i * x i) := by simp only [heq, mul_assoc]
    _ = t * ∑ i, w i * x i := (Finset.mul_sum ..).symm
    _ = 0 := by rw [hs, mul_zero]

private theorem prime_square_class (p : ℕ) (hp : p.Prime) (a : ZMod p) (ha : IsUnit a) :
    (∃ y : ZMod p, IsUnit y ∧ y ^ 2 = a) ↔ jacobiSym a.val p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcop : (a.val : ℤ).gcd p = 1 := by
    simpa only [Int.gcd_natCast_natCast, IsUnit.unit_spec]
      using ZMod.val_coe_unit_coprime ha.unit
  have hsq : IsSquare ((a.val : ℤ) : ZMod p) ↔ IsSquare a := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  constructor
  · rintro ⟨y, _, hy⟩
    rcases jacobiSym.eq_one_or_neg_one hcop with h | h
    · exact h
    · have hns := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp h
      exact False.elim (hns (hsq.mpr ⟨y, by simpa only [pow_two] using hy.symm⟩))
  · intro h
    obtain ⟨y, hy⟩ := hsq.mp (ZMod.isSquare_of_jacobiSym_eq_one h)
    have hy' : y ^ 2 = a := by simpa only [pow_two] using hy.symm
    exact ⟨y, (isUnit_pow_iff two_ne_zero).mp (hy'.symm ▸ ha), hy'⟩

open Classical in
private theorem prime_class_cancel (p k : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (x : Fin k → ZMod p)
    (h3 : 3 ≤ (Finset.univ.filter fun i => Nat.Coprime (x i).val p).card)
    (f : Fin k → Bool) :
    ∃ a : Fin k → ZMod p,
      (∀ i, IsUnit (a i) ∧ ((∃ y : ZMod p, IsUnit y ∧ y ^ 2 = a i) ↔ f i = true)) ∧
        ∑ i, a i * x i = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    ((ZMod.ringChar_zmod_n p).trans_ne (by omega))
  have hgu : IsUnit g := isUnit_iff_ne_zero.mpr (fun h => hg (h ▸ IsSquare.zero))
  let c (i : Fin k) : ZMod p := if f i = true then 1 else g
  have hc (i : Fin k) :
      IsUnit (c i) ∧ ((∃ y : ZMod p, IsUnit y ∧ y ^ 2 = c i) ↔ f i = true) := by
    by_cases hi : f i = true
    · simp only [c, hi, ↓reduceIte, iff_true]
      exact ⟨isUnit_one, 1, isUnit_one, one_pow _⟩
    · refine ⟨by simpa only [c, hi, Bool.false_eq_true, ↓reduceIte] using hgu, ?_⟩
      simp only [c, hi, Bool.false_eq_true, ↓reduceIte, iff_false]
      rintro ⟨y, _, hy⟩
      exact hg ⟨y, by simpa only [pow_two] using hy.symm⟩
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 3)
    (by simpa only [Fintype.card_fin] using h3)
  let s := Finset.univ.map e
  let q := ZMod.ringEquivCongr (pow_one p)
  have hxe (j : Fin 3) : IsUnit (x (e j)) := by
    have h := he ⟨j, rfl⟩
    change e j ∈ Finset.univ.filter (fun i => Nat.Coprime (x i).val p) at h
    have hc : Nat.Coprime (x (e j)).val p := (Finset.mem_filter.mp h).2
    rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val] at hc
  obtain ⟨b, hb, hsum⟩ := unit_square_class_three_sumset_eq_univ p 1 hp h7 (by decide)
    (fun j => q.symm (x (e j)))
    (fun j => (hxe j).map q.symm.toRingHom)
    (fun j => f (e j)) (q.symm (-∑ i ∈ Finset.univ \ s, c i * x i))
  let a := Function.extend e (fun j => q (b j)) c
  have hae (j : Fin 3) : a (e j) = q (b j) := e.injective.extend_apply _ _ j
  have har (i : Fin k) (hi : i ∉ s) : a i = c i :=
    Function.extend_apply' _ _ i
      (fun ⟨j, hj⟩ => hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩))
  have hqb (j : Fin 3) : IsUnit (q (b j)) ∧
      ((∃ y : ZMod p, IsUnit y ∧ y ^ 2 = q (b j)) ↔ f (e j) = true) := by
    refine ⟨(hb j).1.map q.toRingHom, ?_⟩
    have hsquare : (∃ y : ZMod p, IsUnit y ∧ y ^ 2 = q (b j)) ↔
        ∃ y : ZMod (p ^ 1), IsUnit y ∧ y ^ 2 = b j := by
      constructor
      · rintro ⟨y, hy, h⟩
        exact ⟨q.symm y, hy.map q.symm.toRingHom, by
          simpa only [map_pow, q.symm_apply_apply] using congrArg q.symm h⟩
      · rintro ⟨y, hy, h⟩
        exact ⟨q y, hy.map q.toRingHom, by rw [← map_pow, h]⟩
    exact hsquare.trans (hb j).2
  refine ⟨a, fun i => ?_, ?_⟩
  · by_cases hi : i ∈ s
    · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      rw [hae]
      exact hqb j
    · rw [har i hi]
      exact hc i
  · have hsel : ∑ i ∈ s, a i * x i = -∑ i ∈ Finset.univ \ s, c i * x i := by
      rw [Finset.sum_map]
      simpa only [hae, map_sum, map_mul, q.apply_symm_apply]
        using congrArg q hsum
    rw [← Finset.sum_sdiff (Finset.subset_univ s), hsel]
    have hrest : ∑ i ∈ Finset.univ \ s, a i * x i =
        ∑ i ∈ Finset.univ \ s, c i * x i :=
      Finset.sum_congr rfl (fun i hi => by rw [har i (Finset.mem_sdiff.mp hi).2])
    rw [hrest, add_neg_cancel]

private theorem jacobi_reduction (n d : ℕ) [NeZero n] [NeZero d] (hd : d ∣ n)
    (x : ZMod n) :
    jacobiSym (ZMod.castHom hd (ZMod d) x).val d = jacobiSym x.val d := by
  have h : (ZMod.castHom hd (ZMod d) x).val ≡ x.val [MOD d] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [ZMod.natCast_zmod_val, ZMod.castHom_apply, ZMod.cast_eq_val]
  exact jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr h)

private theorem jacobi_cancel_three (n k : ℕ) (hsf : Squarefree n)
    (h7 : ∀ q ∈ n.primeFactors, 7 ≤ q) (x : Fin k → ZMod n)
    (h2 : ∀ q ∈ n.primeFactors,
      2 ≤ (Finset.univ.filter fun i => Nat.Coprime (x i).val q).card)
    (p : ℕ) (hp : p ∈ n.primeFactors)
    (h3 : 3 ≤ (Finset.univ.filter fun i => Nat.Coprime (x i).val p).card) :
    HasWeightedZeroSum (jacobiOneSet n) x := by
  classical
  have : NeZero n := ⟨hsf.ne_zero⟩
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpn := Nat.dvd_of_mem_primeFactors hp
  have : NeZero p := ⟨hpp.ne_zero⟩
  let m := n / p
  have hm : p * m = n := Nat.mul_div_cancel' hpn
  have hmn : m ∣ n := Nat.div_dvd_of_dvd hpn
  have hmsf : Squarefree m := hsf.squarefree_of_dvd hmn
  have : NeZero m := ⟨hmsf.ne_zero⟩
  have hcop : Nat.Coprime p m := Nat.coprime_of_squarefree_mul (hm.symm ▸ hsf)
  let ρ := ZMod.castHom hmn (ZMod m)
  let σ := ZMod.castHom hpn (ZMod p)
  have hm7 (q : ℕ) (hq : q ∈ m.primeFactors) : 7 ≤ q :=
    h7 q (Nat.primeFactors_mono hmn hsf.ne_zero hq)
  have hm2 (q : ℕ) (hq : q ∈ m.primeFactors) :
      2 ≤ (Finset.univ.filter fun i => Nat.Coprime (ρ (x i)).val q).card := by
    simpa only [ρ, coprime_reduction n m q hmn (Nat.dvd_of_mem_primeFactors hq)]
      using h2 q (Nat.primeFactors_mono hmn hsf.ne_zero hq)
  obtain ⟨y, hy, hys⟩ := unit_cancel m k hmsf hm7 (fun i => ρ (x i)) hm2
  let f (i : Fin k) := decide (jacobiSym (y i).val m = 1)
  have hp3 : 3 ≤ (Finset.univ.filter fun i => Nat.Coprime (σ (x i)).val p).card := by
    simpa only [σ, coprime_reduction n p p hpn dvd_rfl] using h3
  obtain ⟨z, hz, hzs⟩ := prime_class_cancel p k hpp (h7 p hp) (fun i => σ (x i)) hp3 f
  have hsign (i : Fin k) : jacobiSym (z i).val p = jacobiSym (y i).val m := by
    have hyc : ((y i).val : ℤ).gcd m = 1 := by
      simpa only [Int.gcd_natCast_natCast, IsUnit.unit_spec]
        using ZMod.val_coe_unit_coprime (hy i).unit
    have hzc : ((z i).val : ℤ).gcd p = 1 := by
      simpa only [Int.gcd_natCast_natCast, IsUnit.unit_spec]
        using ZMod.val_coe_unit_coprime (hz i).1.unit
    rcases jacobiSym.eq_one_or_neg_one hyc with hyone | hyneg
    · rw [hyone]
      apply (prime_square_class p hpp (z i) (hz i).1).mp
      exact (hz i).2.mpr (by simp only [f, hyone, decide_true])
    · rcases jacobiSym.eq_one_or_neg_one hzc with hzone | hzneg
      · have h := (hz i).2.mp ((prime_square_class p hpp (z i) (hz i).1).mpr hzone)
        have hpos : jacobiSym (y i).val m = 1 := of_decide_eq_true h
        exact False.elim ((by decide : (-1 : ℤ) ≠ 1) (hyneg.symm.trans hpos))
      · exact hzneg.trans hyneg.symm
  let E := (ZMod.ringEquivCongr hm).symm.trans (ZMod.chineseRemainder hcop)
  let a (i : Fin k) := E.symm (z i, y i)
  have hE : E.toRingHom = σ.prod ρ := Subsingleton.elim _ _
  have hcoord (i : Fin k) : (σ (a i), ρ (a i)) = (z i, y i) := by
    change (σ.prod ρ) (a i) = (z i, y i)
    rw [← hE]
    exact E.apply_symm_apply _
  have hσ (i : Fin k) : σ (a i) = z i := congrArg Prod.fst (hcoord i)
  have hρ (i : Fin k) : ρ (a i) = y i := congrArg Prod.snd (hcoord i)
  refine ⟨a, fun i => mem_jacobiOneSet_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · exact (Prod.isUnit_iff.mpr ⟨(hz i).1, hy i⟩).map E.symm.toRingHom
  · have hmul : jacobiSym (a i).val n =
        jacobiSym (a i).val p * jacobiSym (a i).val m := by
      simpa only [hm] using jacobiSym.mul_right' ((a i).val : ℤ) hpp.ne_zero hmsf.ne_zero
    rw [hmul, ← jacobi_reduction n p hpn, ← jacobi_reduction n m hmn]
    change jacobiSym (σ (a i)).val p * jacobiSym (ρ (a i)).val m = 1
    rw [hσ, hρ, hsign, ← pow_two]
    apply jacobiSym.sq_one
    simpa only [Int.gcd_natCast_natCast, IsUnit.unit_spec]
      using ZMod.val_coe_unit_coprime (hy i).unit
  · apply E.injective
    change E.toRingHom (∑ i, a i * x i) = E.toRingHom 0
    rw [hE, map_zero]
    apply Prod.ext
    · change σ (∑ i, a i * x i) = 0
      simpa only [map_sum, map_mul, hσ] using hzs
    · change ρ (∑ i, a i * x i) = 0
      simpa only [map_sum, map_mul, hρ] using hys

set_option quotPrecheck false in
/-- `x : Fin k → ZMod n` is an `A`-weighted zero-sum sequence. -/
local notation "IsWeightedZeroSum" n:max k:max A:max x:max =>
  ∃ a : Fin k → ZMod n, (∀ i, a i ∈ A) ∧ ∑ i, a i * x i = 0

open Classical in
/-- **Weighted zero-sum criterion for the Jacobi–Legendre weights.** Let $n$ be a squarefree
natural number all of whose prime divisors are at least $7$, let $p'$ be a prime divisor of $n$,
let $n' = n/p'$, and let $L(n;p')$ be the set of units $x$ of $\mathbb{Z}/n\mathbb{Z}$ whose Jacobi
symbol $\left(\frac{x}{n}\right)$ equals the Legendre symbol $\left(\frac{x}{p'}\right)$. Let
$(x_1, \dots, x_k)$ be a sequence in $\mathbb{Z}/n\mathbb{Z}$ such that for every prime divisor
$p$ of $n$ at least two terms $x_i$ are not divisible by $p$. Suppose that at most one term $x_i$
maps to a unit under the reduction map $\mathbb{Z}/n\mathbb{Z} \to \mathbb{Z}/n'\mathbb{Z}$, or
that for some prime divisor $p$ of $n'$ at least three terms $x_i$ are not divisible by $p$. Then
there are weights $a_1, \dots, a_k \in L(n;p')$ with $a_1 x_1 + \dots + a_k x_k = 0$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7, Lemma 32
(`jis-2024-24.1.7-lem-32`). -/
public theorem jacobi_eq_legendre_weighted_zero_sum (n p' k : ℕ) (hsf : Squarefree n)
    (h7 : ∀ p ∈ n.primeFactors, 7 ≤ p) (hp' : p' ∈ n.primeFactors) (x : Fin k → ZMod n)
    (h2 : ∀ p ∈ n.primeFactors, 2 ≤ (Finset.univ.filter fun i => Nat.Coprime (x i).val p).card)
    (hcase : (Finset.univ.filter fun i =>
        IsUnit (ZMod.castHom (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp'))
          (ZMod (n / p')) (x i))).card ≤ 1 ∨
      ∃ p ∈ (n / p').primeFactors,
        3 ≤ (Finset.univ.filter fun i => Nat.Coprime (x i).val p).card) :
    IsWeightedZeroSum n k (jacobiEqSet n p') x
    := by
  have : NeZero n := ⟨hsf.ne_zero⟩
  have hpp := Nat.prime_of_mem_primeFactors hp'
  have hpn := Nat.dvd_of_mem_primeFactors hp'
  have hn : Odd n := by
    apply Nat.coprime_two_left.mp
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    have htwo := h7 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hsf.ne_zero⟩)
    omega
  let m := n / p'
  have hm : m * p' = n := Nat.div_mul_cancel hpn
  have hmn : m ∣ n := Nat.div_dvd_of_dvd hpn
  have hmsf : Squarefree m := hsf.squarefree_of_dvd hmn
  have : NeZero m := ⟨hmsf.ne_zero⟩
  have : NeZero p' := ⟨hpp.ne_zero⟩
  have hmo : Odd m := (Nat.odd_mul.mp (hm.symm ▸ hn)).1
  let ρ := ZMod.castHom hmn (ZMod m)
  let σ := ZMod.castHom hpn (ZMod p')
  have hm7 (p : ℕ) (hp : p ∈ m.primeFactors) : 7 ≤ p :=
    h7 p (Nat.primeFactors_mono hmn hsf.ne_zero hp)
  have hm2 (p : ℕ) (hp : p ∈ m.primeFactors) :
      2 ≤ (Finset.univ.filter fun i => Nat.Coprime (ρ (x i)).val p).card := by
    simpa only [ρ, coprime_reduction n m p hmn (Nat.dvd_of_mem_primeFactors hp)]
      using h2 p (Nat.primeFactors_mono hmn hsf.ne_zero hp)
  have hkernel : HasWeightedZeroSum (jacobiOneSet m) (fun i => ρ (x i)) := by
    rcases hcase with hfew | ⟨p, hp, hthree⟩
    · apply jacobi_cancel_few m k hmsf hmo hm7 (fun i => ρ (x i)) hm2
      convert hfew using 1
    · apply jacobi_cancel_three m k hmsf hm7 (fun i => ρ (x i)) hm2 p hp
      simpa only [ρ, coprime_reduction n m p hmn (Nat.dvd_of_mem_primeFactors hp)]
        using hthree
  obtain ⟨b, hb, hbs⟩ := hkernel
  obtain ⟨c, hc, hcs⟩ := unit_cancel_prime p' k hpp (h7 p' hp') (fun i => σ (x i))
    (by simpa only [σ, coprime_reduction n p' p' hpn dvd_rfl] using h2 p' hp')
  have lift (i : Fin k) : ∃ a ∈ jacobiEqSet n p', ρ a = b i ∧ σ a = c i :=
    jacobi_kernel_prod_units_subset_crt_image n p' hn hsf hpp hpn (b i)
      (mem_jacobiOneSet_iff.mp (hb i)) (c i) (hc i)
  choose a ha hρ hσ using lift
  refine ⟨a, ha, ?_⟩
  have hcop : Nat.Coprime m p' := Nat.coprime_of_squarefree_mul (hm.symm ▸ hsf)
  let E := (ZMod.ringEquivCongr hm).symm.trans (ZMod.chineseRemainder hcop)
  have hE : E.toRingHom = ρ.prod σ := Subsingleton.elim _ _
  apply E.injective
  change E.toRingHom (∑ i, a i * x i) = E.toRingHom 0
  rw [hE, map_zero]
  apply Prod.ext
  · change ρ (∑ i, a i * x i) = 0
    simpa only [map_sum, map_mul, hρ] using hbs
  · change σ (∑ i, a i * x i) = 0
    simpa only [map_sum, map_mul, hσ] using hcs

end

end MetaMathlibExt
