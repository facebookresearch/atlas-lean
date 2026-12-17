/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.JacobiAgreementCoprimeLift
import MathlibExt.NumberTheory.JacobiKernelLift
import MathlibExt.NumberTheory.UnitWeightedZeroSumPrimePower
import MathlibExt.NumberTheory.WeightedZeroSumCoprimeLift
import MathlibExt.NumberTheory.QuadraticResidueWeightedZeroSumConstants
import MathlibExt.NumberTheory.UnitSquareThreeSumset

/-!
# Davenport constant for Jacobi-symbol-one weights

For odd squarefree moduli, the Jacobi-symbol-one weighted Davenport constant is three
at primes, and is the number of prime factors plus one at nonprime moduli whose prime
factors are at least seven.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7
(arXiv:2111.14477).
-/

open scoped ArithmeticFunction.Omega

namespace MetaMathlibExt

@[expose] public section

set_option quotPrecheck false in
local notation "davenportSet" n:max A:max => {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod n,
  ∃ I : Finset (Fin k), I.Nonempty ∧
    ∃ a : Fin k → ZMod n, (∀ i ∈ I, a i ∈ A) ∧ ∑ i ∈ I, a i * x i = 0}

private theorem unit_row (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (x : Fin k → ZMod p) (hx : (Finset.univ.filter fun i => x i ≠ 0).card ≠ 1) :
    ∃ a : Fin k → ZMod p, (∀ i, IsUnit (a i)) ∧ ∑ i, a i * x i = 0 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  by_cases hz : (Finset.univ.filter fun i => x i ≠ 0).card = 0
  · have hzero (i : Fin k) : x i = 0 := by
      by_contra h
      exact Finset.notMem_empty i ((Finset.card_eq_zero.mp hz) ▸
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    exact ⟨fun _ => 1, fun _ => isUnit_one, by simp [hzero]⟩
  · let e := ZMod.ringEquivCongr (pow_one p)
    have hc (i : Fin k) : (e.symm (x i)).val.Coprime p ↔ x i ≠ 0 := by
      dsimp only [e]
      rw [ZMod.ringEquivCongr_symm, ZMod.ringEquivCongr_val,
        ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val, isUnit_iff_ne_zero]
    obtain ⟨a, ha, hs⟩ := unit_weighted_zero_sum_prime_power p 1 k hp hp2
      (fun i => e.symm (x i)) (by
        simp only [hc]
        omega)
    refine ⟨fun i => e (a i), fun i => (ha i).map e, ?_⟩
    simpa only [map_sum, map_mul, RingEquiv.apply_symm_apply, map_zero] using congrArg e hs

private noncomputable def squarefreeCrt (n : ℕ) (hsf : Squarefree n) :
    ZMod n ≃+* ∀ p : n.primeFactors, ZMod (p : ℕ) :=
  (ZMod.ringEquivCongr (by
    exact (Nat.prod_primeFactors_of_squarefree hsf).symm.trans
      (Finset.prod_coe_sort n.primeFactors id).symm)).trans
    (ZMod.prodEquivPi (fun p : n.primeFactors => (p : ℕ)) (by
      intro p q hpq
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.2)
        (Nat.prime_of_mem_primeFactors q.2)).mpr (Subtype.coe_ne_coe.mpr hpq)))

private theorem unit_full (n k : ℕ) (hn : Odd n) (hsf : Squarefree n)
    (x : Fin k → ZMod n)
    (hx : ∀ p : n.primeFactors,
      (Finset.univ.filter fun i => squarefreeCrt n hsf (x i) p ≠ 0).card ≠ 1) :
    HasWeightedZeroSum {a : ZMod n | IsUnit a} x := by
  classical
  let e := squarefreeCrt n hsf
  have hrow (p : n.primeFactors) := unit_row (p : ℕ) k
    (Nat.prime_of_mem_primeFactors p.2)
    (hn.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors p.2)) (fun i => e (x i) p) (hx p)
  choose a ha hs using hrow
  refine ⟨fun i => e.symm (fun p => a p i), fun i => ?_, ?_⟩
  · exact (Pi.isUnit_iff.mpr (fun p => ha p i)).map e.symm
  · apply e.injective
    ext p
    simpa only [map_sum, map_mul, RingEquiv.apply_symm_apply, Pi.mul_apply,
      Finset.sum_apply, map_zero, Pi.zero_apply] using hs p

private theorem squarefreeCrt_apply (n : ℕ) (hsf : Squarefree n)
    (x : ZMod n) (p : n.primeFactors) :
    squarefreeCrt n hsf x p = ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p) x := by
  exact congrArg (fun f : ZMod n →+* ZMod (p : ℕ) => f x)
    (Subsingleton.elim ((Pi.evalRingHom (fun p : n.primeFactors => ZMod (p : ℕ)) p).comp
      (squarefreeCrt n hsf).toRingHom) (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p)))

private theorem unit_square_mem_jacobiOne (n : ℕ) [NeZero n] (y : ZMod n) (hu : IsUnit y) :
    y ^ 2 ∈ jacobiOneSet n := by
  refine ⟨hu.pow 2, ?_⟩
  have hc : (y.val : ℤ).gcd n = 1 := by
    simpa only [Int.gcd_natCast_natCast, IsUnit.unit_spec] using ZMod.val_coe_unit_coprime hu.unit
  have hm : ((y ^ 2).val : ℤ) % n = (y.val : ℤ) ^ 2 % n :=
    (ZMod.intCast_eq_intCast_iff ..).mp (by simp)
  exact (jacobiSym.mod_left' hm).trans (jacobiSym.sq_one' hc)

private theorem jacobiOne_mul (n : ℕ) [NeZero n] (a b : ZMod n)
    (ha : a ∈ jacobiOneSet n) (hb : b ∈ jacobiOneSet n) : a * b ∈ jacobiOneSet n := by
  refine ⟨ha.1.mul hb.1, ?_⟩
  have hm : ((a * b).val : ℤ) % n = (a.val : ℤ) * b.val % n :=
    (ZMod.intCast_eq_intCast_iff ..).mp (by simp)
  rw [jacobiSym.mod_left' hm, jacobiSym.mul_left, ha.2, hb.2, one_mul]

private theorem fix_nonunit_weight (n : ℕ) (hn : Odd n) (hsf : Squarefree n)
    (x a : ZMod n) (hx : ¬ IsUnit x) (ha : IsUnit a) :
    ∃ b ∈ jacobiOneSet n, b * x = a * x := by
  classical
  let : NeZero n := ⟨hn.pos.ne'⟩
  have hcop : ¬ Nat.Coprime x.val n := by
    intro h
    apply hx
    simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val n).mpr h
  change x.val.gcd n ≠ 1 at hcop
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hcop
  have hpx : p ∣ x.val := hpd.trans (Nat.gcd_dvd_left _ _)
  have hpn : p ∣ n := hpd.trans (Nat.gcd_dvd_right _ _)
  let m := n / p
  have hnm : n = p * m := (Nat.mul_div_cancel' hpn).symm
  clear_value m
  subst n
  have hpm : Nat.Coprime p m := Nat.coprime_of_squarefree_mul hsf
  let f := ZMod.castHom (dvd_mul_right p m) (ZMod p)
  let g := ZMod.castHom (dvd_mul_left m p) (ZMod m)
  obtain ⟨b, hb, hbg⟩ := units_subset_image_jacobi_kernel p m hn hp.prime.not_isSquare
    hpm (g a) (ha.map g)
  change g b = g a at hbg
  refine ⟨b, hb, (ZMod.chineseRemainder hpm).injective ?_⟩
  have he : (ZMod.chineseRemainder hpm).toRingHom = f.prod g := Subsingleton.elim _ _
  change (ZMod.chineseRemainder hpm).toRingHom (b * x) =
    (ZMod.chineseRemainder hpm).toRingHom (a * x)
  rw [he]
  apply Prod.ext
  · have hfx : f x = 0 := by
      rw [← ZMod.natCast_zmod_val x, map_natCast]
      exact (ZMod.natCast_eq_zero_iff x.val p).mpr hpx
    change f (b * x) = f (a * x)
    simp only [map_mul, hfx, mul_zero]
  · change g (b * x) = g (a * x)
    simp only [map_mul, hbg]

private theorem jacobi_full_few_units (n k : ℕ) (hn : Odd n) (hsf : Squarefree n)
    (x : Fin k → ZMod n) (h : HasWeightedZeroSum {a : ZMod n | IsUnit a} x)
    (hx : ∀ i j, IsUnit (x i) → IsUnit (x j) → i = j) :
    HasWeightedZeroSum (jacobiOneSet n) x := by
  classical
  let : NeZero n := ⟨hn.pos.ne'⟩
  obtain ⟨a, ha, hs⟩ := h
  obtain ⟨c, hcu, hc⟩ : ∃ c : ZMod n, IsUnit c ∧ ∀ i, IsUnit (x i) → c * a i = 1 := by
    by_cases hu : ∃ i, IsUnit (x i)
    · obtain ⟨i, hi⟩ := hu
      refine ⟨↑((ha i).unit⁻¹), Units.isUnit _, fun j hj => ?_⟩
      have hji := hx j i hj hi
      subst j
      simpa only [IsUnit.unit_spec] using Units.inv_mul (ha i).unit
    · exact ⟨1, isUnit_one, fun i hi => (hu ⟨i, hi⟩).elim⟩
  have h1 : (1 : ZMod n) ∈ jacobiOneSet n := by
    simpa only [one_pow] using unit_square_mem_jacobiOne n 1 isUnit_one
  have hfix (i : Fin k) : ∃ b ∈ jacobiOneSet n, b * x i = (c * a i) * x i := by
    by_cases hui : IsUnit (x i)
    · exact ⟨1, h1, by rw [hc i hui]⟩
    · exact fix_nonunit_weight n hn hsf (x i) (c * a i) hui (hcu.mul (ha i))
  choose b hb hbx using hfix
  refine ⟨b, hb, ?_⟩
  simp only [hbx, mul_assoc, ← Finset.mul_sum, hs, mul_zero]

private theorem jacobi_full_product_three (p m k : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (hn : Odd (p * m)) (hcop : Nat.Coprime p m) (x : Fin k → ZMod (p * m))
    (h : HasWeightedZeroSum {a : ZMod m | IsUnit a}
      (fun i => ZMod.castHom (dvd_mul_left m p) (ZMod m) (x i)))
    (hx : 3 ≤ (Finset.univ.filter fun i =>
      ZMod.castHom (dvd_mul_right p m) (ZMod p) (x i) ≠ 0).card) :
    HasWeightedZeroSum (jacobiOneSet (p * m)) x := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (p * m) := ⟨hn.pos.ne'⟩
  let f := ZMod.castHom (dvd_mul_right p m) (ZMod p)
  let g := ZMod.castHom (dvd_mul_left m p) (ZMod m)
  obtain ⟨b, hb, hs⟩ := h
  have hlift (i : Fin k) := units_subset_image_jacobi_kernel p m hn
    hp.prime.not_isSquare hcop (b i) (hb i)
  choose a ha hab using hlift
  have hab' (i : Fin k) : g (a i) = b i := hab i
  let e := ZMod.ringEquivCongr (pow_one p)
  let y (i : Fin k) := e.symm (f (a i) * f (x i))
  have hunit (i : Fin k) : IsUnit (y i) ↔ f (x i) ≠ 0 := by
    dsimp only [y]
    rw [isUnit_map_iff, isUnit_iff_ne_zero, mul_ne_zero_iff]
    exact and_iff_right ((ha i).1.map f).ne_zero
  obtain ⟨c, hc, hcs⟩ := unit_square_weighted_zero_sum_prime_power p 1 k hp h7 y (by
    simpa only [hunit] using hx)
  choose u hu huc using hc
  let E := ZMod.chineseRemainder hcop
  let d (i : Fin k) := E.symm (e (u i), 1)
  have hE : E.toRingHom = f.prod g := Subsingleton.elim _ _
  have hd (i : Fin k) : IsUnit (d i) :=
    (Prod.isUnit_iff.mpr ⟨(hu i).map e, isUnit_one⟩).map E.symm
  have hfd (i : Fin k) : f (d i) = e (u i) := by
    have hd := E.apply_symm_apply (e (u i), 1)
    change E.toRingHom (d i) = _ at hd
    rw [hE] at hd
    exact congrArg Prod.fst hd
  have hgd (i : Fin k) : g (d i) = 1 := by
    have hd := E.apply_symm_apply (e (u i), 1)
    change E.toRingHom (d i) = _ at hd
    rw [hE] at hd
    exact congrArg Prod.snd hd
  refine ⟨fun i => a i * d i ^ 2,
    fun i => jacobiOne_mul (p * m) (a i) (d i ^ 2) (ha i)
      (unit_square_mem_jacobiOne (p * m) (d i) (hd i)), E.injective ?_⟩
  change E.toRingHom (∑ i, (a i * d i ^ 2) * x i) = E.toRingHom 0
  rw [hE]
  apply Prod.ext
  · change f (∑ i, (a i * d i ^ 2) * x i) = f 0
    have hps : ∑ i, e (c i) * (f (a i) * f (x i)) = 0 := by
      simpa only [map_sum, map_mul, y, RingEquiv.apply_symm_apply, map_zero] using congrArg e hcs
    have hcu (i : Fin k) : e (c i) = e (u i) ^ 2 := by
      rw [← huc i, map_pow]
    simp only [map_sum, map_mul, map_pow, hfd, map_zero]
    simpa only [hcu, mul_left_comm, mul_assoc] using hps
  · change g (∑ i, (a i * d i ^ 2) * x i) = g 0
    simpa only [map_sum, map_mul, map_pow, hgd, one_pow, mul_one, hab', map_zero] using hs

private theorem jacobi_full_zero_or_three (n k p : ℕ) (hn : Odd n) (hsf : Squarefree n)
    (hp : p.Prime) (hpn : p ∣ n) (h7 : 7 ≤ p) (x : Fin k → ZMod n)
    (hx : ∀ q : n.primeFactors, (Finset.univ.filter fun i =>
      ZMod.castHom (Nat.dvd_of_mem_primeFactors q.2) (ZMod q) (x i) ≠ 0).card ≠ 1)
    (hpcount : (Finset.univ.filter fun i => ZMod.castHom hpn (ZMod p) (x i) ≠ 0).card = 0 ∨
      3 ≤ (Finset.univ.filter fun i => ZMod.castHom hpn (ZMod p) (x i) ≠ 0).card) :
    HasWeightedZeroSum (jacobiOneSet n) x := by
  classical
  let m := n / p
  have hnm : n = p * m := (Nat.mul_div_cancel' hpn).symm
  clear_value m
  subst n
  have hcop : Nat.Coprime p m := Nat.coprime_of_squarefree_mul hsf
  have hsfm : Squarefree m := hsf.squarefree_of_dvd (dvd_mul_left m p)
  let g := ZMod.castHom (dvd_mul_left m p) (ZMod m)
  have hxm (q : m.primeFactors) :
      (Finset.univ.filter fun i => squarefreeCrt m hsfm (g (x i)) q ≠ 0).card ≠ 1 := by
    have hq : (q : ℕ) ∈ (p * m).primeFactors :=
      Nat.primeFactors_mono (dvd_mul_left m p) hn.pos.ne' q.2
    have heq (i : Fin k) : squarefreeCrt m hsfm (g (x i)) q =
        ZMod.castHom (Nat.dvd_of_mem_primeFactors hq) (ZMod q) (x i) := by
      rw [squarefreeCrt_apply]
      exact congrArg (fun f : ZMod (p * m) →+* ZMod (q : ℕ) => f (x i))
        (Subsingleton.elim ((ZMod.castHom (Nat.dvd_of_mem_primeFactors q.2) (ZMod q)).comp g)
          (ZMod.castHom (Nat.dvd_of_mem_primeFactors hq) (ZMod q)))
    simpa only [heq] using hx ⟨q, hq⟩
  have hm := unit_full m k (Nat.odd_mul.mp hn).2 hsfm (fun i => g (x i)) hxm
  rcases hpcount with hzero | hthree
  · let f := ZMod.castHom (dvd_mul_right p m) (ZMod p)
    have hfx (i : Fin k) : f (x i) = 0 := by
      by_contra h
      exact Finset.notMem_empty i ((Finset.card_eq_zero.mp hzero) ▸
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    have hdiv (i : Fin k) : (p : ZMod (p * m)) ∣ x i := by
      let : NeZero (p * m) := ⟨hn.pos.ne'⟩
      have hd : p ∣ (x i).val := (ZMod.natCast_eq_zero_iff (x i).val p).mp (by
        have hh := hfx i
        change (ZMod.castHom (dvd_mul_right p m) (ZMod p)) (x i) = 0 at hh
        rw [← ZMod.natCast_zmod_val (x i), map_natCast] at hh
        exact hh)
      obtain ⟨v, hv⟩ := hd
      refine ⟨(v : ZMod (p * m)), ?_⟩
      rw [← ZMod.natCast_zmod_val (x i), hv, Nat.cast_mul]
    exact weighted_zero_sum_of_image p m k hcop x hdiv (jacobiOneSet (p * m))
      {a : ZMod m | IsUnit a}
      (fun a ha => units_subset_image_jacobi_kernel p m hn hp.prime.not_isSquare hcop a ha) hm
  · exact jacobi_full_product_three p m k hp h7 hn hcop x hm hthree

private theorem support_subset {α β : Type*}
    (P : Finset α) (S : Finset β) (f : α → β → Prop) [DecidableRel f]
    (h : P.card < S.card) :
    ∃ T ⊆ S, T.Nonempty ∧ (∀ p ∈ P, (T.filter (f p)).card ≠ 1) ∧
      (T = S ∨ ∃ p ∈ P, ∀ i ∈ T, ¬ f p i) := by
  classical
  induction P using Finset.strongInductionOn generalizing S
  rename_i P ih
  by_cases hs : ∃ p ∈ P, (S.filter (f p)).card = 1
  · obtain ⟨p, hp, hi⟩ := hs
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hi
    have hiS : i ∈ S := (Finset.mem_filter.mp (hi.symm ▸ Finset.mem_singleton_self i)).1
    have hp0 := Finset.card_pos.mpr ⟨p, hp⟩
    have hic : (P.erase p).card < (S.erase i).card := by
      rw [Finset.card_erase_of_mem hp, Finset.card_erase_of_mem hiS]
      omega
    obtain ⟨T, hT, hne, ht, _⟩ := ih (P.erase p) (Finset.erase_ssubset hp) (S.erase i) hic
    have hzero (j : β) (hjT : j ∈ T) : ¬ f p j := by
      intro hjf
      have hjS := Finset.mem_erase.mp (hT hjT)
      have hji : j = i := Finset.mem_singleton.mp (hi ▸ Finset.mem_filter.mpr ⟨hjS.2, hjf⟩)
      exact hjS.1 hji
    refine ⟨T, hT.trans (Finset.erase_subset _ _), hne, ?_, Or.inr ⟨p, hp, hzero⟩⟩
    intro q hq
    by_cases hqp : q = p
    · subst q
      have hz : T.filter (f p) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨hjT, hjf⟩ := Finset.mem_filter.mp hj
        exact hzero j hjT hjf
      simp [hz]
    · exact ht q (Finset.mem_erase.mpr ⟨hqp, hq⟩)
  · push Not at hs
    exact ⟨S, Finset.Subset.refl S, Finset.card_pos.mp (by omega), hs, Or.inl rfl⟩

private theorem jacobi_forcing (n : ℕ) (hn : Odd n) (hsf : Squarefree n)
    (hnp : ¬ n.Prime) (h7 : ∀ p ∈ n.primeFactors, 7 ≤ p) :
    0 < Ω n + 1 ∧ ∀ x : Fin (Ω n + 1) → ZMod n,
      HasWeightedZeroSumSubseq (jacobiOneSet n) x := by
  classical
  let : NeZero n := ⟨hn.pos.ne'⟩
  refine ⟨by omega, fun x => ?_⟩
  have h1 : (1 : ZMod n) ∈ jacobiOneSet n := by
    simpa only [one_pow] using unit_square_mem_jacobiOne n 1 isUnit_one
  by_cases hz : ∃ i, x i = 0
  · obtain ⟨i, hi⟩ := hz
    exact ⟨{i}, Finset.singleton_nonempty i, fun _ => 1, fun _ _ => h1, by simp [hi]⟩
  push Not at hz
  have hn1 : n ≠ 1 := by
    intro h
    subst n
    exact hz ⟨0, by omega⟩ (Subsingleton.elim _ _)
  have hnpos := hn.pos
  have hk : 3 ≤ Ω n + 1 := by
    have hp : 0 < Ω n := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega)
    have hne : Ω n ≠ 1 := fun h => hnp (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h)
    omega
  have hcard : n.primeFactors.card = Ω n := by
    rw [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
    exact (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hsf.ne_zero).mpr hsf
  let red (p : ℕ) (i : Fin (Ω n + 1)) : ZMod p := (x i).val
  obtain ⟨T, _, hT, hsupp, hfeature⟩ := support_subset n.primeFactors Finset.univ
    (fun p i => red p i ≠ 0) (by
      simp only [Finset.card_univ, Fintype.card_fin, hcard]
      omega)
  let y (i : Fin (Ω n + 1)) := if i ∈ T then x i else 0
  have hred (q : n.primeFactors) (i : Fin (Ω n + 1)) :
      ZMod.castHom (Nat.dvd_of_mem_primeFactors q.2) (ZMod q) (y i) =
        if i ∈ T then red q i else 0 := by
    dsimp only [y]
    split_ifs
    · rw [← ZMod.natCast_zmod_val (x i), map_natCast]
    · exact map_zero _
  have hy (q : n.primeFactors) : (Finset.univ.filter fun i =>
      ZMod.castHom (Nat.dvd_of_mem_primeFactors q.2) (ZMod q) (y i) ≠ 0).card ≠ 1 := by
    have heq : (Finset.univ.filter fun i =>
        ZMod.castHom (Nat.dvd_of_mem_primeFactors q.2) (ZMod q) (y i) ≠ 0) =
          T.filter (fun i => red q i ≠ 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hred]
      split_ifs with hi <;> simp [hi]
    rw [heq]
    exact hsupp q q.2
  have hJacobi : HasWeightedZeroSum (jacobiOneSet n) y := by
    rcases hfeature with hfull | ⟨p, hp, hzero⟩
    · have hyx : y = x := by
        funext i
        simp only [y, hfull, Finset.mem_univ, ite_true]
      have hxc (q : n.primeFactors) : (Finset.univ.filter fun i =>
          ZMod.castHom (Nat.dvd_of_mem_primeFactors q.2) (ZMod q) (x i) ≠ 0).card ≠ 1 := by
        simpa only [hyx] using hy q
      rw [hyx]
      by_cases hunit : ∀ i j, IsUnit (x i) → IsUnit (x j) → i = j
      · exact jacobi_full_few_units n (Ω n + 1) hn hsf x
          (unit_full n (Ω n + 1) hn hsf x (fun q => by
            simpa only [squarefreeCrt_apply] using hxc q)) hunit
      · push Not at hunit
        obtain ⟨i, j, hi, hj, hij⟩ := hunit
        have hjmem : j ∈ (Finset.univ : Finset (Fin (Ω n + 1))).erase i := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact hij.symm
        have hrest : (((Finset.univ : Finset (Fin (Ω n + 1))).erase i).erase j).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hjmem,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨l, hl⟩ := hrest
        have hlj := (Finset.mem_erase.mp hl).1
        have hli := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        obtain ⟨q, hq⟩ : ∃ q : n.primeFactors, squarefreeCrt n hsf (x l) q ≠ 0 := by
          by_contra h
          push Not at h
          apply hz l
          apply (squarefreeCrt n hsf).injective
          ext q
          simpa only [map_zero, Pi.zero_apply] using h q
        let : Fact (q : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
        let f := ZMod.castHom (Nat.dvd_of_mem_primeFactors q.2) (ZMod q)
        have hfi : f (x i) ≠ 0 := (hi.map f).ne_zero
        have hfj : f (x j) ≠ 0 := (hj.map f).ne_zero
        have hfl : f (x l) ≠ 0 := by
          simpa only [squarefreeCrt_apply] using hq
        have hsub : ({i, j, l} : Finset (Fin (Ω n + 1))) ⊆
            Finset.univ.filter (fun t => f (x t) ≠ 0) := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ t, ?_⟩
          rcases ht with rfl | rfl | rfl <;> assumption
        have hthree : 3 ≤ (Finset.univ.filter fun t => f (x t) ≠ 0).card := by
          have hh := Finset.card_le_card hsub
          have hic : i ∉ ({j, l} : Finset (Fin (Ω n + 1))) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hij, hli.symm⟩
          have hjc : j ∉ ({l} : Finset (Fin (Ω n + 1))) := by
            simpa only [Finset.mem_singleton] using hlj.symm
          simpa only [Finset.card_insert_of_notMem hic,
            Finset.card_insert_of_notMem hjc, Finset.card_singleton] using hh
        exact jacobi_full_zero_or_three n (Ω n + 1) q hn hsf
          (Nat.prime_of_mem_primeFactors q.2) (Nat.dvd_of_mem_primeFactors q.2)
          (h7 q q.2) x hxc (Or.inr hthree)
    · have hcount : (Finset.univ.filter fun i =>
          ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) (y i) ≠ 0).card = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hh := (Finset.mem_filter.mp hi).2
        rw [hred ⟨p, hp⟩ i] at hh
        split_ifs at hh with hiT
        · exact hzero i hiT hh
        · exact hh rfl
      exact jacobi_full_zero_or_three n (Ω n + 1) p hn hsf
        (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
        (h7 p hp) y hy (Or.inl hcount)
  obtain ⟨a, ha, hs⟩ := hJacobi
  refine ⟨T, hT, a, fun i _ => ha i, ?_⟩
  simpa [y, mul_ite, Finset.sum_ite] using hs

private theorem jacobiOneSet_prime (p : ℕ) (hp : p.Prime) :
    jacobiOneSet p = {x : ZMod p | ∃ y : ZMod p, IsUnit y ∧ y ^ 2 = x} := by
  let : Fact p.Prime := ⟨hp⟩
  ext x
  constructor
  · rintro ⟨hu, hj⟩
    have hs : IsSquare x := by
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
        ZMod.isSquare_of_jacobiSym_eq_one hj
    obtain ⟨y, hy⟩ := hs
    refine ⟨y, ?_, ?_⟩
    · rw [isUnit_iff_ne_zero]
      intro h
      exact hu.ne_zero (by simpa [h] using hy)
    · simpa only [pow_two] using hy.symm
  · rintro ⟨y, hu, rfl⟩
    exact unit_square_mem_jacobiOne p y hu

private theorem jacobi_davenport_lower_bound (n : ℕ) (hsf : Squarefree n)
    (k : ℕ) (hk : 0 < k ∧ ∀ x : Fin k → ZMod n,
      HasWeightedZeroSumSubseq (jacobiOneSet n) x) : Ω n + 1 ≤ k := by
  classical
  have hcard : n.primeFactors.card = Ω n := by
    rw [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
    exact (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hsf.ne_zero).mpr hsf
  by_contra hlt
  obtain ⟨e⟩ : Nonempty (Fin k ↪ n.primeFactors) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_fin, Fintype.card_coe, hcard]
      omega)
  let x (i : Fin k) : ZMod n := (n / (e i).val : ℕ)
  obtain ⟨I, hI, a, ha, hsum⟩ := hk.2 x
  obtain ⟨i, hi⟩ := hI
  let p := (e i).val
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (e i).property
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors (e i).property
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom hpn (ZMod p)
  have hcop : Nat.Coprime (n / p) p :=
    Nat.coprime_of_squarefree_mul ((Nat.div_mul_cancel hpn).symm ▸ hsf)
  have hx (j : Fin k) (hji : j ≠ i) : f (x j) = 0 := by
    have hq : ((e j).val).Prime := Nat.prime_of_mem_primeFactors (e j).property
    have hqn : (e j).val ∣ n := Nat.dvd_of_mem_primeFactors (e j).property
    have hpq : p ≠ (e j).val := by
      intro h
      exact hji (e.injective (Subtype.ext h.symm))
    have hd : p ∣ n / (e j).val :=
      (Nat.dvd_div_iff_mul_dvd hqn).mpr
        (((Nat.coprime_primes hq hp).mpr hpq.symm).mul_dvd_of_dvd_of_dvd hqn hpn)
    simpa only [f, x, map_natCast] using (ZMod.natCast_eq_zero_iff ..).mpr hd
  have hs : f (a i) * ((n / p : ℕ) : ZMod p) = 0 := by
    have hm := congrArg f hsum
    rw [map_sum, map_zero, Finset.sum_eq_single i] at hm
    · simpa only [map_mul, f, x, map_natCast] using hm
    · intro j hj hji
      rw [map_mul, hx j hji, mul_zero]
    · exact fun h => (h hi).elim
  have hau : IsUnit (f (a i)) := (ha i hi).1.map f
  have hxu : IsUnit ((n / p : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime (n / p) p).mpr hcop
  exact (hau.mul hxu).ne_zero hs

/-- **Davenport constant for the weights of Jacobi symbol one.** For a
natural number $n$ and $A \subseteq \mathbb{Z}/n\mathbb{Z}$, let $D_A(n)$ denote the least positive
integer $k$ such that every sequence $(x_1, \dots, x_k)$ in $\mathbb{Z}/n\mathbb{Z}$ has a
nonempty set $J$ of indices and weights $a_i \in A$ for $i \in J$ with
$\sum_{i \in J} a_i x_i = 0$. Let $n$ be an odd squarefree natural number and let
$S(n)$ be the set of units $x$ of $\mathbb{Z}/n\mathbb{Z}$ with Jacobi symbol
$\left(\frac{x}{n}\right) = 1$. If $n$ is prime, then $D_{S(n)}(n) = 3$. If $n$ is not prime and
every prime divisor of $n$ is at least $7$, then $D_{S(n)}(n) = \Omega(n) + 1$, where $\Omega(n)$ is
the number of prime factors of $n$ counted with multiplicity.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7, Theorem 23
(`jis-2024-24.1.7-thm-23`). -/
public theorem jacobi_davenport_constant (n : ℕ) (hn : Odd n) (hsf : Squarefree n) :
    (n.Prime → IsLeast (davenportSet n (jacobiOneSet n)) 3) ∧
    (¬ n.Prime → (∀ p ∈ n.primeFactors, 7 ≤ p) →
      IsLeast (davenportSet n (jacobiOneSet n)) (Ω n + 1))
    := by
  constructor
  · intro hp
    rw [jacobiOneSet_prime n hp]
    exact (quadratic_residue_weighted_zero_sum_constants n hp
      (hn.ne_two_of_dvd_nat (dvd_refl n))).2
  · intro hnp h7
    exact ⟨jacobi_forcing n hn hsf hnp h7, fun k hk => jacobi_davenport_lower_bound n hsf k hk⟩

end

end MetaMathlibExt
