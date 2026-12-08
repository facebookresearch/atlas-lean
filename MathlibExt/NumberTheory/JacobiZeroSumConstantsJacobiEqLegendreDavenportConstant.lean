/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.JacobiAgreementCoprimeLift
import Mathlib.Data.ZMod.QuotientRing
import MathlibExt.NumberTheory.JacobiAgreementChineseRemainder
import MathlibExt.NumberTheory.JacobiKernelLift
import MathlibExt.NumberTheory.UnitWeightedZeroSumPrimePower
import MathlibExt.NumberTheory.WeightedZeroSumCoprimeLift
import MathlibExt.NumberTheory.UnitSquareThreeSumset

/-!
# Davenport constant of the Jacobi–Legendre weights

For squarefree `n` with every prime divisor at least seven, a distinguished prime divisor
`p'`, and `Ω n ≠ 2`, the Jacobi agreement weights have Davenport constant `Ω n + 1`.
The lower bound uses isolated prime coordinates. The upper bound uses unit-weighted
zero sums, Jacobi-kernel lifts, and the Chinese remainder theorem.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7
(arXiv:2111.14477), Theorem 33 (`jis-2024-24.1.7-thm-33`).
-/

open scoped ArithmeticFunction.Omega

namespace MetaMathlibExt

set_option quotPrecheck false in
local notation "davenportSet" n:max A:max => {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod n,
  ∃ I : Finset (Fin k), I.Nonempty ∧
    ∃ a : Fin k → ZMod n, (∀ i ∈ I, a i ∈ A) ∧ ∑ i ∈ I, a i * x i = 0}

private noncomputable def primeCRT (n : ℕ) (hsf : Squarefree n) :
    ZMod n ≃+* ∀ p : n.primeFactors, ZMod (p : ℕ) :=
  (ZMod.ringEquivCongr (show n = ∏ p : n.primeFactors, (p : ℕ) from by
    exact (Nat.prod_primeFactors_of_squarefree hsf).symm.trans
      (Finset.prod_coe_sort n.primeFactors (fun p : ℕ => p)).symm)).trans
    (ZMod.prodEquivPi (fun p : n.primeFactors => (p : ℕ)) (fun p q hpq =>
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.property)
        (Nat.prime_of_mem_primeFactors q.property)).mpr (fun h => hpq (Subtype.ext h))))

private lemma primeCRT_apply (n : ℕ) (hsf : Squarefree n) (x : ZMod n)
    (p : n.primeFactors) :
    primeCRT n hsf x p = ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) (ZMod (p : ℕ)) x :=
  congrArg (fun f : ZMod n →+* ZMod (p : ℕ) => f x)
    (Subsingleton.elim ((Pi.evalRingHom _ p).comp (primeCRT n hsf).toRingHom) _)

private lemma omega_eq_card (n : ℕ) (hsf : Squarefree n) : Ω n = n.primeFactors.card := by
  exact ((ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree
    hsf.ne_zero).mpr hsf).symm

private noncomputable def unitIndices {n k : ℕ} (x : Fin k → ZMod n) : Finset (Fin k) :=
  @Finset.filter (Fin k) (fun i => IsUnit (x i)) (fun _ => Classical.propDecidable _) Finset.univ

private lemma mem_unitIndices {n k : ℕ} (x : Fin k → ZMod n) (i : Fin k) :
    i ∈ unitIndices x ↔ IsUnit (x i) := by simp [unitIndices]

private lemma prime_unit_sum (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (x : Fin k → ZMod p) (h : 2 ≤ (unitIndices x).card) :
    HasWeightedZeroSum {a : ZMod p | IsUnit a} x := by
  have hprime := unit_weighted_zero_sum_prime_power p 1 k hp hp2
  rw [pow_one] at hprime
  apply hprime x
  let : NeZero p := ⟨hp.ne_zero⟩
  have hi (i : Fin k) : Nat.Coprime (x i).val p ↔ IsUnit (x i) := by
    rw [← ZMod.isUnit_iff_coprime (x i).val p, ZMod.natCast_zmod_val]
  apply h.trans
  apply Finset.card_le_card
  intro i hiu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (hi i).mpr ((mem_unitIndices x i).mp hiu)

private lemma unit_sum (n k : ℕ) (hsf : Squarefree n)
    (h7 : ∀ p ∈ n.primeFactors, 7 ≤ p) (x : Fin k → ZMod n)
    (h : ∀ p : n.primeFactors,
      2 ≤ (unitIndices (fun i => primeCRT n hsf (x i) p)).card) :
    HasWeightedZeroSum {a : ZMod n | IsUnit a} x := by
  classical
  have hp (p : n.primeFactors) : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.property
  choose a ha hs using fun p : n.primeFactors =>
    prime_unit_sum p k (hp p) (by have := h7 p p.property; omega)
      (fun i => primeCRT n hsf (x i) p) (h p)
  let e := primeCRT n hsf
  refine ⟨fun i => e.symm (fun p => a p i), ?_, e.injective ?_⟩
  · intro i
    exact (Pi.isUnit_iff.mpr fun p => ha p i).map e.symm.toRingHom
  · simp only [map_sum, map_mul, RingEquiv.apply_symm_apply, map_zero]
    ext p
    simpa only [Finset.sum_apply, Pi.mul_apply, Pi.zero_apply, e] using hs p

private lemma davenport_lower (n : ℕ) (hsf : Squarefree n) (A : Set (ZMod n))
    (hA : ∀ a ∈ A, IsUnit a) (k : ℕ) (hk : k ∈ davenportSet n A) : Ω n + 1 ≤ k := by
  classical
  by_contra! hlt
  have hcard : k ≤ n.primeFactors.card := by rw [← omega_eq_card n hsf]; omega
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin k)
    (by simpa only [Fintype.card_fin] using hcard)
  let g (i : Fin k) : n.primeFactors := ⟨f i, hf ⟨i, rfl⟩⟩
  let e := primeCRT n hsf
  let x (i : Fin k) := e.symm (fun p => if p = g i then 1 else 0)
  obtain ⟨I, hI, a, ha, hs⟩ := hk.2 x
  obtain ⟨i, hi⟩ := hI
  have hp : (g i : ℕ).Prime := Nat.prime_of_mem_primeFactors (g i).property
  let : Fact (g i : ℕ).Prime := ⟨hp⟩
  have hunit : IsUnit (e (a i) (g i)) :=
    ((hA _ (ha i hi)).map e.toRingHom).map (Pi.evalRingHom _ (g i))
  apply hunit.ne_zero
  have hsum := congrArg (fun z => e z (g i)) hs
  simp only [map_sum, map_mul, Finset.sum_apply, Pi.mul_apply, map_zero, Pi.zero_apply,
    x, RingEquiv.apply_symm_apply] at hsum
  rw [Finset.sum_eq_single_of_mem i hi] at hsum
  · simpa only [ite_true, mul_one] using hsum
  · intro j _ hji
    have hne : g i ≠ g j := fun heq => hji (f.injective (congrArg Subtype.val heq)).symm
    simp only [hne, ite_false, mul_zero]


private lemma subseq_embed (n k l : ℕ) (A : Set (ZMod n)) (x : Fin k → ZMod n)
    (f : Fin l ↪ Fin k) (h : HasWeightedZeroSumSubseq A (fun i => x (f i))) :
    HasWeightedZeroSumSubseq A x := by
  classical
  obtain ⟨I, hI, a, ha, hs⟩ := h
  let w := Function.extend f a (fun _ => 0)
  have hw (i : Fin l) : w (f i) = a i := f.injective.extend_apply a _ i
  refine ⟨I.map f, hI.map, w, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    rw [hw]
    exact ha j hj
  · simpa only [Finset.sum_map, hw] using hs

private noncomputable def splitCRT (n d : ℕ) (hd : d ∣ n) (hc : Nat.Coprime d (n / d)) :
    ZMod n ≃+* ZMod d × ZMod (n / d) :=
  (ZMod.ringEquivCongr (Nat.mul_div_cancel' hd).symm).trans (ZMod.chineseRemainder hc)

private lemma splitCRT_fst (n d : ℕ) (hd : d ∣ n) (hc : Nat.Coprime d (n / d))
    (x : ZMod n) : (splitCRT n d hd hc x).1 = ZMod.castHom hd (ZMod d) x :=
  congrArg (fun f : ZMod n →+* ZMod d => f x)
    (Subsingleton.elim ((RingHom.fst _ _).comp (splitCRT n d hd hc).toRingHom) _)

private lemma splitCRT_snd (n d : ℕ) (hd : d ∣ n) (hc : Nat.Coprime d (n / d))
    (x : ZMod n) :
    (splitCRT n d hd hc x).2 = ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) x :=
  congrArg (fun f : ZMod n →+* ZMod (n / d) => f x)
    (Subsingleton.elim ((RingHom.snd _ _).comp (splitCRT n d hd hc).toRingHom) _)

private lemma factor_subseq_lift (n d k : ℕ) (hn : n ≠ 0) (hd : d ∣ n)
    (hc : Nat.Coprime d (n / d)) (A : Set (ZMod n)) (B : Set (ZMod (n / d)))
    (hAB : ∀ b ∈ B, ∃ a ∈ A,
      ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) a = b)
    (x : Fin k → ZMod n) (hx : ∀ i, ZMod.castHom hd (ZMod d) (x i) = 0)
    (h : HasWeightedZeroSumSubseq B
      (fun i => ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) (x i))) :
    HasWeightedZeroSumSubseq A x := by
  classical
  let : NeZero n := ⟨hn⟩
  obtain ⟨I, hI, b, hb, hs⟩ := h
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let r := ZMod.ringEquivCongr (Nat.mul_div_cancel' hd)
  let T (i : Fin (Fintype.card I)) := r.symm (x (e i))
  have hT (i : Fin (Fintype.card I)) : (d : ZMod (d * (n / d))) ∣ T i := by
    have hdv : d ∣ (x (e i)).val := (ZMod.natCast_eq_zero_iff _ _).mp (by
      simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using hx (e i))
    have hv : (d : ZMod n) ∣ x (e i) := by
      obtain ⟨v, hv⟩ := hdv
      refine ⟨(v : ZMod n), ?_⟩
      rw [← ZMod.natCast_zmod_val (x (e i)), hv, Nat.cast_mul]
    simpa [T] using r.symm.toRingHom.map_dvd hv
  have hcast (i : Fin (Fintype.card I)) :
      ZMod.castHom (dvd_mul_left (n / d) d) (ZMod (n / d)) (T i) =
        ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) (x (e i)) :=
    congrArg (fun f : ZMod n →+* ZMod (n / d) => f (x (e i)))
      (Subsingleton.elim
        ((ZMod.castHom (dvd_mul_left (n / d) d) (ZMod (n / d))).comp r.symm.toRingHom) _)
  obtain ⟨a, ha, has⟩ := weighted_zero_sum_of_image d (n / d) (Fintype.card I) hc T hT
    (r ⁻¹' A) B (by
      intro z hz
      obtain ⟨w, hw, hzw⟩ := hAB z hz
      exact ⟨r.symm w, by simpa only [Set.mem_preimage, RingEquiv.apply_symm_apply] using hw,
        (congrArg (fun f : ZMod n →+* ZMod (n / d) => f w)
          (Subsingleton.elim
            ((ZMod.castHom (dvd_mul_left (n / d) d) (ZMod (n / d))).comp
              r.symm.toRingHom) _)).trans hzw⟩)
    ⟨fun i => b (e i), fun i => hb _ (e i).property, by
      simp only [hcast]
      exact (e.sum_comp _).trans ((Finset.sum_coe_sort I _).trans hs)⟩
  let w (i : Fin k) := if hi : i ∈ I then r (a (e.symm ⟨i, hi⟩)) else 0
  have hw (i : Fin (Fintype.card I)) : w (e i) = r (a i) := by simp [w]
  refine ⟨I, hI, w, ?_, ?_⟩
  · intro i hi
    simpa [w, hi] using ha (e.symm ⟨i, hi⟩)
  · rw [← Finset.sum_coe_sort I, ← e.sum_comp]
    simpa only [map_sum, map_mul, T, RingEquiv.apply_symm_apply, hw, map_zero]
      using congrArg r has

private lemma zero_prime_of_nonunit (n : ℕ) (hsf : Squarefree n) (x : ZMod n)
    (hx : ¬ IsUnit x) : ∃ p : n.primeFactors, primeCRT n hsf x p = 0 := by
  classical
  by_contra! h
  apply hx
  have hu : IsUnit (primeCRT n hsf x) := Pi.isUnit_iff.mpr fun p => by
    let : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    exact isUnit_iff_ne_zero.mpr (h p)
  have hmap := hu.map (primeCRT n hsf).symm.toRingHom
  change IsUnit ((primeCRT n hsf).symm (primeCRT n hsf x)) at hmap
  simpa only [RingEquiv.symm_apply_apply] using hmap

private lemma product_jacobi (n : ℕ) (a b : ZMod n) :
    jacobiSym (a * b).val n = jacobiSym a.val n * jacobiSym b.val n := by
  rw [ZMod.val_mul, Int.natCast_mod, Nat.cast_mul, ← jacobiSym.mod_left, jacobiSym.mul_left]

private lemma kernel_square_mul (n : ℕ) (a b : ZMod n)
    (ha : a ∈ jacobiOneSet n) (hb : IsUnit b) : a * b ^ 2 ∈ jacobiOneSet n := by
  refine ⟨ha.1.mul (hb.pow 2), ?_⟩
  have hcop : (b.val : ℤ).gcd n = 1 := by
    simpa only [Int.gcd_natCast_natCast, IsUnit.unit_spec] using ZMod.val_coe_unit_coprime hb.unit
  rw [product_jacobi, ha.2, one_mul, pow_two, product_jacobi, ← pow_two]
  exact jacobiSym.sq_one hcop


private lemma modulus_odd (n : ℕ) (hsf : Squarefree n)
    (h7 : ∀ p ∈ n.primeFactors, 7 ≤ p) : Odd n := by
  apply Nat.coprime_two_left.mp
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  intro h
  have := h7 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hsf.ne_zero⟩)
  omega

private lemma factor_omega (n p : ℕ) (hsf : Squarefree n) (hp : p.Prime) (hd : p ∣ n) :
    Ω (n / p) + 1 = Ω n := by
  have hm0 : n / p ≠ 0 := (Nat.div_ne_zero_iff_of_dvd hd).mpr ⟨hsf.ne_zero, hp.ne_zero⟩
  have h := ArithmeticFunction.cardFactors_mul hp.ne_zero hm0
  rw [Nat.mul_div_cancel' hd, ArithmeticFunction.cardFactors_apply_prime hp] at h
  omega

private lemma sparse_prime_lift (n k : ℕ) (hsf : Squarefree n) (hk : Ω n + 1 ≤ k)
    (x : Fin k → ZMod n) (p : n.primeFactors)
    (hsparse : (unitIndices (fun i => primeCRT n hsf (x i) p)).card < 2)
    (A : Set (ZMod n)) (B : Set (ZMod (n / p)))
    (hAB : ∀ b ∈ B, ∃ a ∈ A,
      ZMod.castHom (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors p.property))
        (ZMod (n / p)) a = b)
    (hsub : ∀ y : Fin (Ω (n / p) + 1) → ZMod (n / p), HasWeightedZeroSumSubseq B y) :
    HasWeightedZeroSumSubseq A x := by
  classical
  have hp : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.property
  let : Fact (p : ℕ).Prime := ⟨hp⟩
  have hpn := Nat.dvd_of_mem_primeFactors p.property
  have hcop : Nat.Coprime (p : ℕ) (n / p) :=
    Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hpn).symm ▸ hsf)
  have hmΩ := factor_omega n p hsf hp hpn
  have hz : Ω (n / p) + 1 ≤
      (Finset.univ.filter fun i => primeCRT n hsf (x i) p = 0).card := by
    have hc : (Finset.univ.filter fun i => primeCRT n hsf (x i) p = 0) =
        Finset.univ \ unitIndices (fun i => primeCRT n hsf (x i) p) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        mem_unitIndices, isUnit_iff_ne_zero, not_not]
    rw [hc, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin (Ω (n / p) + 1)) (by simpa only [Fintype.card_fin] using hz)
  have hx (i : Fin (Ω (n / p) + 1)) : ZMod.castHom hpn (ZMod (p : ℕ)) (x (f i)) = 0 := by
    rw [← primeCRT_apply n hsf]
    exact (Finset.mem_filter.mp (hf ⟨i, rfl⟩)).2
  apply subseq_embed n k (Ω (n / p) + 1) A x f
  exact factor_subseq_lift n p _ hsf.ne_zero hpn hcop A B hAB (fun i => x (f i)) hx
    (hsub (fun i => ZMod.castHom (Nat.div_dvd_of_dvd hpn) (ZMod (n / p)) (x (f i))))

private lemma unit_upper (n : ℕ) (hsf : Squarefree n)
    (h7 : ∀ p ∈ n.primeFactors, 7 ≤ p) (k : ℕ) (hk : Ω n + 1 ≤ k)
    (x : Fin k → ZMod n) : HasWeightedZeroSumSubseq {a : ZMod n | IsUnit a} x := by
  classical
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    by_cases hfull : ∀ p : n.primeFactors,
        2 ≤ (unitIndices (fun i => primeCRT n hsf (x i) p)).card
    · exact (unit_sum n k hsf h7 x hfull).hasWeightedZeroSumSubseq (by omega)
    · obtain ⟨p, hp⟩ := not_forall.mp hfull
      have hpn := Nat.dvd_of_mem_primeFactors p.property
      have hcop : Nat.Coprime (p : ℕ) (n / p) :=
        Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hpn).symm ▸ hsf)
      apply sparse_prime_lift n k hsf hk x p (by omega) {a | IsUnit a} {b | IsUnit b}
      · intro b hb
        let e := splitCRT n p hpn hcop
        refine ⟨e.symm (1, b), (Prod.isUnit_iff.mpr ⟨isUnit_one, hb⟩).map e.symm.toRingHom, ?_⟩
        rw [← splitCRT_snd n p hpn hcop]
        exact congrArg Prod.snd (e.apply_symm_apply (1, b))
      · intro y
        exact ih (n / p) (Nat.div_lt_self (Nat.pos_of_ne_zero hsf.ne_zero)
          (Nat.prime_of_mem_primeFactors p.property).one_lt)
          (hsf.squarefree_of_dvd (Nat.div_dvd_of_dvd hpn))
          (fun q hq => h7 q (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpn) hsf.ne_zero hq))
          (Ω (n / p) + 1) le_rfl y

private lemma kernel_lift_unit (n p : ℕ) (hsf : Squarefree n) (hn : Odd n)
    (hp : p.Prime) (hpn : p ∣ n) (b : ZMod (n / p)) (hb : IsUnit b) :
    ∃ a ∈ jacobiOneSet n,
      ZMod.castHom (Nat.div_dvd_of_dvd hpn) (ZMod (n / p)) a = b := by
  have hcop : Nat.Coprime p (n / p) :=
    Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hpn).symm ▸ hsf)
  have h := units_subset_image_jacobi_kernel p (n / p)
    ((Nat.mul_div_cancel' hpn).symm ▸ hn) hp.prime.not_isSquare hcop b hb
  obtain ⟨a, ha, hab⟩ := h
  let r := ZMod.ringEquivCongr (Nat.mul_div_cancel' hpn)
  refine ⟨r a, ⟨ha.1.map r.toRingHom, ?_⟩, ?_⟩
  · simpa only [ZMod.ringEquivCongr_val, Nat.mul_div_cancel' hpn, r] using ha.2
  · exact (congrArg (fun f : ZMod (p * (n / p)) →+* ZMod (n / p) => f a)
      (Subsingleton.elim ((ZMod.castHom (Nat.div_dvd_of_dvd hpn) (ZMod (n / p))).comp
        r.toRingHom) (ZMod.castHom (dvd_mul_left (n / p) p) (ZMod (n / p))))).trans hab

private lemma kernel_adjust_nonunit (n : ℕ) (hsf : Squarefree n) (hn : Odd n)
    (x : ZMod n) (hx : ¬ IsUnit x) (a : ZMod n) (ha : IsUnit a) :
    ∃ b ∈ jacobiOneSet n, b * x = a * x := by
  obtain ⟨p, hp⟩ := zero_prime_of_nonunit n hsf x hx
  have hpn := Nat.dvd_of_mem_primeFactors p.property
  have hcop : Nat.Coprime (p : ℕ) (n / p) :=
    Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hpn).symm ▸ hsf)
  obtain ⟨b, hb, hba⟩ := kernel_lift_unit n p hsf hn
    (Nat.prime_of_mem_primeFactors p.property) hpn
    (ZMod.castHom (Nat.div_dvd_of_dvd hpn) (ZMod (n / p)) a)
    (ha.map (ZMod.castHom (Nat.div_dvd_of_dvd hpn) (ZMod (n / p))))
  refine ⟨b, hb, (splitCRT n p hpn hcop).injective ?_⟩
  apply Prod.ext
  · simp only [map_mul, Prod.fst_mul, splitCRT_fst, ← primeCRT_apply n hsf, hp, mul_zero]
  · simp only [map_mul, Prod.snd_mul, splitCRT_snd, hba]

private lemma kernel_one (n : ℕ) : (1 : ZMod n) ∈ jacobiOneSet n := by
  refine ⟨isUnit_one, ?_⟩
  by_cases h : n = 1
  · subst n
    exact jacobiSym.one_right _
  · rw [ZMod.val_one'' h, Nat.cast_one, jacobiSym.one_left]


private lemma kernel_few_units (n k : ℕ) (hsf : Squarefree n) (hn : Odd n)
    (h7 : ∀ p ∈ n.primeFactors, 7 ≤ p) (x : Fin k → ZMod n)
    (hfull : ∀ p : n.primeFactors,
      2 ≤ (unitIndices (fun i => primeCRT n hsf (x i) p)).card)
    (hfew : (unitIndices x).card ≤ 1) :
    HasWeightedZeroSum (jacobiOneSet n) x := by
  classical
  obtain ⟨b, hb, hbs⟩ := unit_sum n k hsf h7 x hfull
  have hnormalized : ∃ c : Fin k → ZMod n, (∀ i, IsUnit (c i)) ∧
      ∑ i, c i * x i = 0 ∧ ∀ i, IsUnit (x i) → c i ∈ jacobiOneSet n := by
    by_cases h : ∃ j, IsUnit (x j)
    · obtain ⟨j, hj⟩ := h
      let u : (ZMod n)ˣ := (hb j).unit⁻¹
      let c (i : Fin k) := (u : ZMod n) * b i
      have hcj : c j = 1 := by
        dsimp only [c, u]
        simpa only [IsUnit.unit_spec] using Units.inv_mul (hb j).unit
      refine ⟨c, fun i => u.isUnit.mul (hb i), ?_, ?_⟩
      · calc
          ∑ i, c i * x i = (u : ZMod n) * ∑ i, b i * x i := by
            simp only [c, Finset.mul_sum, mul_assoc]
          _ = 0 := by rw [hbs, mul_zero]
      · intro i hi
        have hij : i = j := Finset.card_le_one.mp hfew i
          ((mem_unitIndices x i).mpr hi) j
          ((mem_unitIndices x j).mpr hj)
        rw [hij, hcj]
        exact kernel_one n
    · exact ⟨b, hb, hbs, fun i hi => (h ⟨i, hi⟩).elim⟩
  obtain ⟨c, hc, hcs, hgood⟩ := hnormalized
  have hadjust (i : Fin k) : ∃ a ∈ jacobiOneSet n, a * x i = c i * x i := by
    by_cases hi : IsUnit (x i)
    · exact ⟨c i, hgood i hi, rfl⟩
    · exact kernel_adjust_nonunit n hsf hn (x i) hi (c i) (hc i)
  choose a ha hax using hadjust
  exact ⟨a, ha, by simpa only [hax] using hcs⟩

private lemma kernel_three (n k : ℕ) (hsf : Squarefree n) (hn : Odd n)
    (h7 : ∀ p ∈ n.primeFactors, 7 ≤ p) (x : Fin k → ZMod n)
    (hfull : ∀ p : n.primeFactors,
      2 ≤ (unitIndices (fun i => primeCRT n hsf (x i) p)).card)
    (p : n.primeFactors)
    (hthree : 3 ≤ (unitIndices (fun i => primeCRT n hsf (x i) p)).card) :
    HasWeightedZeroSum (jacobiOneSet n) x := by
  classical
  have hp : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.property
  let : Fact (p : ℕ).Prime := ⟨hp⟩
  have hpn := Nat.dvd_of_mem_primeFactors p.property
  have hcop : Nat.Coprime (p : ℕ) (n / p) :=
    Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hpn).symm ▸ hsf)
  let e := splitCRT n p hpn hcop
  let f := ZMod.castHom hpn (ZMod (p : ℕ))
  let g := ZMod.castHom (Nat.div_dvd_of_dvd hpn) (ZMod (n / p))
  obtain ⟨c, hc, hcs⟩ := unit_sum n k hsf h7 x hfull
  choose b hb hbc using fun i => kernel_lift_unit n p hsf hn hp hpn (g (c i)) ((hc i).map g)
  have hv : 3 ≤ (unitIndices (fun i => f (b i) * f (x i))).card := by
    apply hthree.trans
    apply Finset.card_le_card
    intro i hi
    apply (mem_unitIndices _ i).mpr
    apply ((hb i).1.map f).mul
    rw [← primeCRT_apply n hsf]
    exact (mem_unitIndices _ i).mp hi
  have hsquare := unit_square_weighted_zero_sum_prime_power p 1 k hp (h7 p p.property)
  rw [pow_one] at hsquare
  obtain ⟨v, hv, hvs⟩ := hsquare (fun i => f (b i) * f (x i)) (by
    apply hv.trans
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (mem_unitIndices _ i).mp hi)
  choose t ht htv using hv
  let u (i : Fin k) := e.symm (t i, 1)
  have hu (i : Fin k) : IsUnit (u i) :=
    (Prod.isUnit_iff.mpr ⟨ht i, isUnit_one⟩).map e.symm.toRingHom
  have huf (i : Fin k) : f (u i) = t i := by
    rw [← splitCRT_fst n p hpn hcop]
    exact congrArg Prod.fst (e.apply_symm_apply (t i, 1))
  have hug (i : Fin k) : g (u i) = 1 := by
    rw [← splitCRT_snd n p hpn hcop]
    exact congrArg Prod.snd (e.apply_symm_apply (t i, 1))
  refine ⟨fun i => b i * u i ^ 2, fun i => kernel_square_mul n (b i) (u i) (hb i) (hu i),
    e.injective ?_⟩
  apply Prod.ext
  · change (e (∑ i, (b i * u i ^ 2) * x i)).1 = (e 0).1
    rw [splitCRT_fst, splitCRT_fst]
    simpa only [map_sum, map_mul, map_pow, huf, htv, map_zero, mul_assoc, mul_comm,
      mul_left_comm, f] using hvs
  · change (e (∑ i, (b i * u i ^ 2) * x i)).2 = (e 0).2
    rw [splitCRT_snd, splitCRT_snd]
    simpa only [map_sum, map_mul, map_pow, hug, one_pow, mul_one, hbc, map_zero, g]
      using congrArg g hcs

private lemma zero_of_two_units (n k : ℕ) (hsf : Squarefree n) (x : Fin k → ZMod n)
    (hcount : ∀ p : n.primeFactors,
      (unitIndices (fun i => primeCRT n hsf (x i) p)).card ≤ 2)
    (i j : Fin k) (hij : i ≠ j) (hi : IsUnit (x i)) (hj : IsUnit (x j))
    (l : Fin k) (hli : l ≠ i) (hlj : l ≠ j) : x l = 0 := by
  classical
  apply (primeCRT n hsf).injective
  ext p
  let : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  rw [map_zero]
  change primeCRT n hsf (x l) p = 0
  by_contra h
  let S := unitIndices (fun a => primeCRT n hsf (x a) p)
  have hiS : i ∈ S := (mem_unitIndices _ i).mpr
    ((hi.map (primeCRT n hsf).toRingHom).map (Pi.evalRingHom _ p))
  have hjS : j ∈ S := (mem_unitIndices _ j).mpr
    ((hj.map (primeCRT n hsf).toRingHom).map (Pi.evalRingHom _ p))
  have hlS : l ∈ S := (mem_unitIndices _ l).mpr (isUnit_iff_ne_zero.mpr h)
  have hle := Finset.card_le_card (show {i, j, l} ⊆ S by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hiS
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hjS
    exact Finset.mem_singleton.mp ha ▸ hlS)
  have hcard : ({i, j, l} : Finset (Fin k)).card = 3 := by simp [hij, hli.symm, hlj.symm]
  rw [hcard] at hle
  have := hcount p
  change S.card ≤ 2 at this
  omega

private lemma zero_card_of_two_units (n k : ℕ) (hsf : Squarefree n) (x : Fin k → ZMod n)
    (hcount : ∀ p : n.primeFactors,
      (unitIndices (fun i => primeCRT n hsf (x i) p)).card ≤ 2)
    (htwo : 2 ≤ (unitIndices x).card) :
    k - 2 ≤ (Finset.univ.filter fun i => x i = 0).card := by
  classical
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp htwo
  have hiu := (mem_unitIndices x i).mp hi
  have hju := (mem_unitIndices x j).mp hj
  let T := (Finset.univ.erase i).erase j
  have hjT : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have hTcard : T.card = k - 2 := by
    dsimp only [T]
    rw [Finset.card_erase_of_mem hjT, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  rw [← hTcard]
  apply Finset.card_le_card
  intro l hl
  have hlj := (Finset.mem_erase.mp hl).1
  have hli := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, zero_of_two_units n k hsf x hcount
    i j hij hiu hju l hli hlj⟩

private lemma zero_subseq (n k : ℕ) (A : Set (ZMod n)) (hA : (1 : ZMod n) ∈ A)
    (x : Fin k → ZMod n) (h : ∃ i, x i = 0) : HasWeightedZeroSumSubseq A x := by
  obtain ⟨i, hi⟩ := h
  exact ⟨{i}, Finset.singleton_nonempty i, fun _ => 1, fun _ _ => hA,
    by simpa only [Finset.sum_singleton, one_mul] using hi⟩


private lemma kernel_upper (n : ℕ) (hsf : Squarefree n)
    (h7 : ∀ p ∈ n.primeFactors, 7 ≤ p) (hΩ : 2 ≤ Ω n) (k : ℕ) (hk : Ω n + 1 ≤ k)
    (x : Fin k → ZMod n) : HasWeightedZeroSumSubseq (jacobiOneSet n) x := by
  classical
  have hn := modulus_odd n hsf h7
  by_cases hfull : ∀ p : n.primeFactors,
      2 ≤ (unitIndices (fun i => primeCRT n hsf (x i) p)).card
  · by_cases hthree : ∃ p : n.primeFactors,
        3 ≤ (unitIndices (fun i => primeCRT n hsf (x i) p)).card
    · obtain ⟨p, hp⟩ := hthree
      exact (kernel_three n k hsf hn h7 x hfull p hp).hasWeightedZeroSumSubseq (by omega)
    · by_cases hfew : (unitIndices x).card ≤ 1
      · exact (kernel_few_units n k hsf hn h7 x hfull hfew).hasWeightedZeroSumSubseq (by omega)
      · have hz := zero_card_of_two_units n k hsf x (by
          intro p
          have hp : ¬ 3 ≤ (unitIndices (fun i => primeCRT n hsf (x i) p)).card :=
            fun h => hthree ⟨p, h⟩
          omega) (by omega)
        have hpos : 0 < (Finset.univ.filter fun i => x i = 0).card := by omega
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
        exact zero_subseq n k (jacobiOneSet n) (kernel_one n) x
          ⟨i, (Finset.mem_filter.mp hi).2⟩
  · obtain ⟨p, hp⟩ := not_forall.mp hfull
    have hpn := Nat.dvd_of_mem_primeFactors p.property
    apply sparse_prime_lift n k hsf hk x p (by omega) (jacobiOneSet n) {b | IsUnit b}
    · exact kernel_lift_unit n p hsf hn (Nat.prime_of_mem_primeFactors p.property) hpn
    · intro y
      exact unit_upper (n / p) (hsf.squarefree_of_dvd (Nat.div_dvd_of_dvd hpn))
        (fun q hq => h7 q (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpn) hsf.ne_zero hq))
        (Ω (n / p) + 1) le_rfl y

private lemma cast_primeCRT (n m : ℕ) (hsfn : Squarefree n) (hsfm : Squarefree m)
    (hm : m ∣ n) (x : ZMod n) (p : m.primeFactors) :
    primeCRT m hsfm (ZMod.castHom hm (ZMod m) x) p = primeCRT n hsfn x
      ⟨p, Nat.primeFactors_mono hm hsfn.ne_zero p.property⟩ := by
  rw [primeCRT_apply, primeCRT_apply]
  exact congrArg (fun f : ZMod n →+* ZMod (p : ℕ) => f x)
    (Subsingleton.elim ((ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property)
      (ZMod (p : ℕ))).comp (ZMod.castHom hm (ZMod m))) _)

private lemma agreement_components (n p' k : ℕ) (hsf : Squarefree n) (hn : Odd n)
    (hp' : p'.Prime) (hp'n : p' ∣ n) (x : Fin k → ZMod n)
    (hkernel : HasWeightedZeroSum (jacobiOneSet (n / p'))
      (fun i => ZMod.castHom (Nat.div_dvd_of_dvd hp'n) (ZMod (n / p')) (x i)))
    (hunit : HasWeightedZeroSum {a : ZMod p' | IsUnit a}
      (fun i => ZMod.castHom hp'n (ZMod p') (x i))) :
    HasWeightedZeroSum (jacobiEqSet n p') x := by
  classical
  obtain ⟨a, ha, has⟩ := hkernel
  obtain ⟨b, hb, hbs⟩ := hunit
  choose w hw hwa hwb using fun i =>
    jacobi_kernel_prod_units_subset_crt_image n p' hn hsf hp' hp'n (a i) (ha i) (b i) (hb i)
  have hc : Nat.Coprime p' (n / p') :=
    Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hp'n).symm ▸ hsf)
  refine ⟨w, hw, (splitCRT n p' hp'n hc).injective ?_⟩
  apply Prod.ext
  · rw [splitCRT_fst, splitCRT_fst]
    simpa only [map_sum, map_mul, map_zero, hwb] using hbs
  · rw [splitCRT_snd, splitCRT_snd]
    simpa only [map_sum, map_mul, map_zero, hwa] using has

private lemma agreement_one (n p' : ℕ) (hn : n ≠ 1) : (1 : ZMod n) ∈ jacobiEqSet n p' := by
  refine ⟨isUnit_one, ?_⟩
  rw [ZMod.val_one'' hn, Nat.cast_one, jacobiSym.one_left, jacobiSym.one_left]

@[expose] public section

/-- **Davenport constant of the Jacobi–Legendre weights.** For a
natural number $n$ and $A \subseteq \mathbb{Z}/n\mathbb{Z}$, let $D_A(n)$ denote the least positive
integer $k$ such that every sequence $(x_1, \dots, x_k)$ in $\mathbb{Z}/n\mathbb{Z}$ has a
nonempty set $J$ of indices and weights $a_i \in A$ for $i \in J$ with
$\sum_{i \in J} a_i x_i = 0$. Let $n$ be a squarefree natural number all of whose prime divisors are
at least $7$, with $\Omega(n) \ne 2$, where $\Omega(n)$ is the number of prime factors of $n$
counted with multiplicity. Let $p'$ be a prime divisor of $n$ and let $L(n;p')$ be the set of units
$x$ of $\mathbb{Z}/n\mathbb{Z}$ whose Jacobi symbol $\left(\frac{x}{n}\right)$ equals the Legendre
symbol $\left(\frac{x}{p'}\right)$. Then $D_{L(n;p')}(n) = \Omega(n) + 1$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7, Theorem 33
(`jis-2024-24.1.7-thm-33`). -/
public theorem jacobi_eq_legendre_davenport_constant (n p' : ℕ) (hsf : Squarefree n)
    (h7 : ∀ p ∈ n.primeFactors, 7 ≤ p) (hΩ : Ω n ≠ 2) (hp' : p' ∈ n.primeFactors) :
    IsLeast (davenportSet n (jacobiEqSet n p')) (Ω n + 1) := by
  classical
  have hpp := Nat.prime_of_mem_primeFactors hp'
  have hpn := Nat.dvd_of_mem_primeFactors hp'
  have hn1 : n ≠ 1 := by rintro rfl; simp at hp'
  have hpos : 0 < Ω n := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by
    have := hsf.ne_zero
    omega)
  refine ⟨⟨by omega, fun x => ?_⟩, fun k hk =>
    davenport_lower n hsf (jacobiEqSet n p') (fun a ha => ha.1) k hk⟩
  change HasWeightedZeroSumSubseq (jacobiEqSet n p') x
  by_cases hprime : Ω n = 1
  · have hnprime := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hprime
    have heq : p' = n := (Nat.prime_dvd_prime_iff_eq hpp hnprime).mp hpn
    obtain ⟨I, hI, a, ha, hs⟩ := unit_upper n hsf h7 (Ω n + 1) le_rfl x
    exact ⟨I, hI, a, fun i hi => ⟨ha i hi, by rw [heq]⟩, hs⟩
  have hΩ3 : 3 ≤ Ω n := by omega
  have hn := modulus_odd n hsf h7
  by_cases hz : ∃ i, x i = 0
  · exact zero_subseq n _ (jacobiEqSet n p') (agreement_one n p' hn1) x hz
  by_cases hfull : ∀ p : n.primeFactors,
      2 ≤ (unitIndices (fun i => primeCRT n hsf (x i) p)).card
  · let m := n / p'
    have hm : m ∣ n := Nat.div_dvd_of_dvd hpn
    have hsfm := hsf.squarefree_of_dvd hm
    have h7m : ∀ p ∈ m.primeFactors, 7 ≤ p :=
      fun p hp => h7 p (Nat.primeFactors_mono hm hsf.ne_zero hp)
    let g := ZMod.castHom hm (ZMod m)
    let y (i : Fin (Ω n + 1)) := g (x i)
    have hfullm : ∀ p : m.primeFactors,
        2 ≤ (unitIndices (fun i => primeCRT m hsfm (y i) p)).card := by
      intro p
      have heq : (fun i => primeCRT m hsfm (y i) p) =
          (fun i => primeCRT n hsf (x i) ⟨p, Nat.primeFactors_mono hm hsf.ne_zero p.property⟩) :=
        funext fun i => cast_primeCRT n m hsf hsfm hm (x i) p
      rw [heq]
      exact hfull _
    have hunit : HasWeightedZeroSum {a : ZMod p' | IsUnit a}
        (fun i => ZMod.castHom hpn (ZMod p') (x i)) := by
      apply prime_unit_sum p' (Ω n + 1) hpp (by have := h7 p' hp'; omega)
      have heq : (fun i => ZMod.castHom hpn (ZMod p') (x i)) =
          (fun i => primeCRT n hsf (x i) ⟨p', hp'⟩) :=
        funext fun i => (primeCRT_apply n hsf (x i) ⟨p', hp'⟩).symm
      rw [heq]
      exact hfull _
    by_cases hthree : ∃ p : m.primeFactors,
        3 ≤ (unitIndices (fun i => primeCRT m hsfm (y i) p)).card
    · obtain ⟨p, hp⟩ := hthree
      have hsum := agreement_components n p' _ hsf hn hpp hpn x
        (kernel_three m _ hsfm (modulus_odd m hsfm h7m) h7m y hfullm p hp) hunit
      exact hsum.hasWeightedZeroSumSubseq (by omega)
    by_cases hfew : (unitIndices y).card ≤ 1
    · have hsum := agreement_components n p' _ hsf hn hpp hpn x
        (kernel_few_units m _ hsfm (modulus_odd m hsfm h7m) h7m y hfullm hfew) hunit
      exact hsum.hasWeightedZeroSumSubseq (by omega)
    have hycard := zero_card_of_two_units m (Ω n + 1) hsfm y (by
      intro p
      have hp : ¬ 3 ≤ (unitIndices (fun i => primeCRT m hsfm (y i) p)).card :=
        fun h => hthree ⟨p, h⟩
      omega) (by omega)
    obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 2)
      (by simp only [Fintype.card_fin]; omega : Fintype.card (Fin 2) ≤
        (Finset.univ.filter fun i => y i = 0).card)
    have hy (i : Fin 2) : g (x (f i)) = 0 := (Finset.mem_filter.mp (hf ⟨i, rfl⟩)).2
    let : Fact p'.Prime := ⟨hpp⟩
    have hcop : Nat.Coprime p' (n / p') :=
      Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hpn).symm ▸ hsf)
    have hu (i : Fin 2) : IsUnit (ZMod.castHom hpn (ZMod p') (x (f i))) := by
      apply isUnit_iff_ne_zero.mpr
      intro hi
      apply hz
      refine ⟨f i, (splitCRT n p' hpn hcop).injective ?_⟩
      apply Prod.ext
      · simpa only [splitCRT_fst, map_zero, Prod.fst_zero] using hi
      · simpa only [splitCRT_snd, map_zero, Prod.snd_zero, g, m] using hy i
    have hkernel : HasWeightedZeroSum (jacobiOneSet m) (fun i : Fin 2 => g (x (f i))) :=
      ⟨fun _ => 1, fun _ => kernel_one m, by simp only [hy, mul_zero, Finset.sum_const_zero]⟩
    have hunit2 := prime_unit_sum p' 2 hpp (by have := h7 p' hp'; omega)
      (fun i => ZMod.castHom hpn (ZMod p') (x (f i))) (by
        have hidx : unitIndices (fun i : Fin 2 => ZMod.castHom hpn (ZMod p') (x (f i))) =
            Finset.univ := by
          ext i
          simp only [mem_unitIndices, Finset.mem_univ, iff_true]
          exact hu i
        rw [hidx, Finset.card_univ, Fintype.card_fin])
    have hsum := agreement_components n p' 2 hsf hn hpp hpn (fun i => x (f i)) hkernel hunit2
    exact subseq_embed n (Ω n + 1) 2 (jacobiEqSet n p') x f
      (hsum.hasWeightedZeroSumSubseq (by decide))
  · obtain ⟨p, hp⟩ := not_forall.mp hfull
    have hd := Nat.dvd_of_mem_primeFactors p.property
    have hmΩ := factor_omega n p hsf (Nat.prime_of_mem_primeFactors p.property) hd
    apply sparse_prime_lift n (Ω n + 1) hsf le_rfl x p (by omega)
      (jacobiEqSet n p') (jacobiOneSet (n / p))
    · exact jacobi_kernel_subset_image_jacobi_eq_legendre n p p' hn
        (Nat.prime_of_mem_primeFactors p.property) hpp hd hpn
        (Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hd).symm ▸ hsf))
    · intro y
      exact kernel_upper (n / p) (hsf.squarefree_of_dvd (Nat.div_dvd_of_dvd hd))
        (fun q hq => h7 q (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) hsf.ne_zero hq))
        (by omega) (Ω (n / p) + 1) le_rfl y

end

end MetaMathlibExt
