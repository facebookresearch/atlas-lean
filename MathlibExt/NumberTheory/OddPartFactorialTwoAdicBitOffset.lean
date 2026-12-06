/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.OddPartFactorialTwoAdicExistsTwoAdicOddDoubleFactorialLimit
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.Ring

/-!
# The 2-adic offset between unstable and stable factorial bits

For natural numbers `d < e`, one 2-adic constant translates the first `d` unstable bits of
`od((2^e)!)` to the stable bits in the same positions, modulo `2^d`. We construct the
constant as the negative product of the limit of the odd factorial parts and the limit of
the normalized odd double factorials. As in Davis's proof, taking differences at consecutive
indices before summing reduces the calculation to a geometric sum. If $z,w$ satisfy the
factorial-limit and normalized odd-double-factorial-limit congruences at every $e \ge 3$,
then $zw$ is congruent to the normalized consecutive factorial difference modulo $2^{e-1}$
at every such exponent. These same congruences force any $K$ translating the unstable bits to
satisfy $K = -zw$.

## References

* Donald M. Davis, *Some 2-adic Integers Related to the Odd Part of 2^e!*, Journal of Integer
  Sequences 29 (2026), Article 26.3.1, pp. 1–10, Theorem 1 (p. 3), Theorems 12 and 14 (p. 6),
  and the joint proof of Theorems 1 and 14 (pp. 6–7), using Lemma 5 (p. 4), Corollary 8 (p. 5),
  and Definition 11 (p. 6).
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Davis/davis9.pdf
* Donald M. Davis, *Binomial Coefficients Involving Infinite Powers of Primes*, American
  Mathematical Monthly 121 (2014), pp. 734–737, Corollary 1.2 (the factorial limit).
* The factorial splitting and odd-part bijection in the proof of `oddPart_factorial_congr_previous`
  in `MathlibExt.NumberTheory.OddPartFactorialTwoAdic` give the dyadic step used here.
-/

namespace MetaMathlibExt

private abbrev oddFactorial (e : ℕ) : ℕ := oddPart (Nat.factorial (2 ^ e))

private theorem oddFactorial_succ (e : ℕ) :
    oddFactorial (e + 1) = oddFactorial e * oddDoubleFactorial (e + 1) := by
  let odd : ℕ →* ℕ :=
    { toFun := oddPart
      map_one' := by simp [oddPart_eq]
      map_mul' := fun a b ↦ Nat.ordCompl_mul a b 2 }
  have hinterval : Finset.Ico (2 ^ e + 1) (2 ^ (e + 1) + 1) = dyadicUpperHalf (e + 1) := by
    ext i
    rw [Finset.mem_Ico, mem_dyadicUpperHalf, Nat.add_sub_cancel]
    omega
  have hle : (2 : ℕ) ^ e ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ e)
  have hfac : Nat.factorial (2 ^ (e + 1)) =
      Nat.factorial (2 ^ e) * ∏ i ∈ dyadicUpperHalf (e + 1), i := by
    rw [← Finset.prod_Ico_id_eq_factorial (2 ^ (e + 1)),
      ← Finset.prod_Ico_id_eq_factorial (2 ^ e), ← hinterval]
    exact (Finset.prod_Ico_consecutive id (by omega) (Nat.succ_le_succ hle)).symm
  have hbij := oddPart_bijOn_upperHalf_oddSet (e + 1) (by omega)
  calc
    oddFactorial (e + 1) = oddFactorial e * ∏ i ∈ dyadicUpperHalf (e + 1), oddPart i := by
      change odd (Nat.factorial (2 ^ (e + 1))) = _
      rw [hfac, map_mul, map_prod]
      rfl
    _ = oddFactorial e * oddDoubleFactorial (e + 1) := by
      congr 1
      have hpos : 0 < (2 : ℕ) ^ (e + 1) := by positivity
      rw [oddDoubleFactorial_eq, oddRangeProduct_eq,
        Finset.Icc_sub_one_right_eq_Ico_of_not_isMin hpos.not_isMin]
      exact Finset.prod_nbij oddPart (fun _ hi ↦ hbij.mapsTo hi) hbij.injOn hbij.surjOn
        (fun _ _ ↦ rfl)

-- The two odd ranges meet at the even number `2 ^ e`, which contributes to neither.
private theorem oddDoubleFactorial_succ_mul_block (e : ℕ) (he : 1 ≤ e) :
    oddDoubleFactorial (e + 1) = oddDoubleFactorial e * oddProductBlock (e + 1) := by
  have hpos : 0 < (2 : ℕ) ^ e := pow_pos (by decide) _
  have hle : (2 : ℕ) ^ e ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ e)
  have hnot : ¬ Odd ((2 : ℕ) ^ e) := Nat.not_odd_iff_even.mpr
    ((show Even (2 : ℕ) by decide).pow_of_ne_zero (by omega))
  have hsplit :
      (Finset.Icc 1 (2 ^ (e + 1) - 1)).filter Odd =
        (Finset.Icc 1 (2 ^ e - 1)).filter Odd ∪
          (Finset.Icc (2 ^ e + 1) (2 ^ (e + 1) - 1)).filter Odd := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    by_cases hj : j = 2 ^ e
    · subst j
      simp [hnot]
    · by_cases ho : Odd j
      · simp only [ho, and_true]
        omega
      · simp [ho]
  have hdis : Disjoint ((Finset.Icc 1 (2 ^ e - 1)).filter Odd)
      ((Finset.Icc (2 ^ e + 1) (2 ^ (e + 1) - 1)).filter Odd) := by
    refine Finset.disjoint_left.mpr ?_
    intro j hlo hhi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hlo hhi
    omega
  simp only [oddDoubleFactorial, oddProductBlock, oddRangeProduct, Nat.add_sub_cancel]
  rw [hsplit, Finset.prod_union hdis]

private theorem oddDoubleFactorial_eq_prod_blocks (e : ℕ) (he : 1 ≤ e) :
    oddDoubleFactorial e = ∏ m ∈ Finset.Icc 2 e, oddProductBlock m := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ e he ih =>
    rw [oddDoubleFactorial_succ_mul_block e he, ih,
      Finset.prod_Icc_succ_top (by omega : 2 ≤ e + 1) oddProductBlock]

/--
**Odd part of a dyadic factorial as a product of odd blocks.** For every natural number
$e \ge 1$,
$$\mathrm{od}((2^e)!) = \prod_{m=2}^{e} h(m)^{e+1-m},$$
where $\mathrm{od}(n)$ is the odd part of $n$ and $h(m)$ is the product of the odd numbers from
$2^{m-1}+1$ to $2^m-1$.

Source: Donald M. Davis, *Some 2-adic Integers Related to the Odd Part of 2^e!*, Journal of Integer
Sequences 29 (2026), Article 26.3.1, Proposition 3.
-/
public theorem oddPart_factorial_eq_prod_h (e : ℕ) (he : 1 ≤ e) :
    oddPart (Nat.factorial (2 ^ e)) =
      ∏ m ∈ Finset.Icc 2 e, oddProductBlock m ^ (e + 1 - m) := by
  induction e, he using Nat.le_induction with
  | base =>
    have h : oddPart (Nat.factorial (2 ^ 1)) = 1 := by
      rw [show Nat.factorial (2 ^ 1) = 2 ^ 1 * 1 by decide]
      exact Nat.ordCompl_pow_mul_of_not_dvd 1 Nat.prime_two (by decide)
    rw [h]
    decide
  | succ e he ih =>
    -- The next odd row supplies one further copy of each of the previous blocks.
    have hstep : oddPart (Nat.factorial (2 ^ (e + 1))) =
        oddPart (Nat.factorial (2 ^ e)) * oddDoubleFactorial (e + 1) := oddFactorial_succ e
    have htop : 2 ≤ e + 1 := by omega
    calc
      _ = (∏ m ∈ Finset.Icc 2 e, oddProductBlock m ^ (e + 1 - m)) *
            ∏ m ∈ Finset.Icc 2 (e + 1), oddProductBlock m := by
        rw [hstep, ih, oddDoubleFactorial_eq_prod_blocks (e + 1) (by omega)]
      _ = (∏ m ∈ Finset.Icc 2 e, oddProductBlock m ^ (e + 1 + 1 - m)) *
            oddProductBlock (e + 1) := by
        rw [Finset.prod_Icc_succ_top htop oddProductBlock, ← mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun m hm ↦ ?_
        have hm' := (Finset.mem_Icc.mp hm).2
        rw [show e + 1 + 1 - m = (e + 1 - m) + 1 by omega, pow_succ]
      _ = _ := by
        rw [Finset.prod_Icc_succ_top htop (fun m ↦ oddProductBlock m ^ (e + 1 + 1 - m))]
        simp

private theorem oddFactorial_dvd_sub {k a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hk : k ≤ a + 1) :
    (2 : ℤ) ^ k ∣ (oddFactorial b : ℤ) - (oddFactorial a : ℤ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h := oddPart_factorial_congr_previous (n + 1) (by omega)
    rw [Nat.add_sub_cancel] at h
    have hstep : (2 : ℤ) ^ k ∣ (oddFactorial (n + 1) : ℤ) - (oddFactorial n : ℤ) := by
      exact (pow_dvd_pow 2 (by omega : k ≤ n + 1)).trans (by simpa [dvd_neg] using dvd_neg.mpr h)
    simpa only [sub_add_sub_cancel] using dvd_add hstep ih

private abbrev normalizedOddDoubleFactorial (s : ℕ) : ℤ :=
  ((oddDoubleFactorial s : ℤ) - 1) / (2 : ℤ) ^ s

-- Dividing consecutive factorials by the same power of two preserves the exact increment.
private theorem oddFactorial_div_succ (e j : ℕ) (he : 2 ≤ e) :
    (oddFactorial (e + (j + 1)) : ℤ) / 2 ^ (e + 1) =
      (oddFactorial (e + j) : ℤ) / 2 ^ (e + 1) +
        2 ^ j * oddFactorial (e + j) * normalizedOddDoubleFactorial (e + j + 1) := by
  have hd := (oddDoubleFactorial_normalized_congr (e + j + 1) (by omega)).1
  have hdouble : (oddDoubleFactorial (e + j + 1) : ℤ) =
      1 + (2 : ℤ) ^ (e + j + 1) * normalizedOddDoubleFactorial (e + j + 1) := by
    rw [show (2 : ℤ) ^ (e + j + 1) * normalizedOddDoubleFactorial (e + j + 1) =
      (oddDoubleFactorial (e + j + 1) : ℤ) - 1 from Int.mul_ediv_cancel' hd]
    ring
  rw [← Nat.add_assoc, oddFactorial_succ, Nat.cast_mul, hdouble]
  rw [show e + j + 1 = (e + 1) + j by omega, pow_add]
  rw [show (oddFactorial (e + j) : ℤ) *
      (1 + (2 : ℤ) ^ (e + 1) * 2 ^ j * normalizedOddDoubleFactorial (e + 1 + j)) =
      (oddFactorial (e + j) : ℤ) +
        (2 : ℤ) ^ (e + 1) * (2 ^ j * oddFactorial (e + j) *
          normalizedOddDoubleFactorial (e + 1 + j)) by ring,
    Int.add_mul_ediv_left _ _ (by positivity)]

private theorem reduction_eq_iff (d : ℕ) (x y : ℤ_[2]) :
    PadicInt.toZModPow d x = PadicInt.toZModPow d y ↔ (2 : ℤ_[2]) ^ d ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton, Nat.cast_ofNat]

-- Both the existence and uniqueness proofs use the same telescope at precision `d`.
private theorem unstable_add_neg_mul_congr (z w : ℤ_[2]) (d e : ℕ) (he : 2 ≤ e)
    (ha : ∀ j : ℕ, (oddFactorial (e + j) : ZMod (2 ^ d)) = PadicInt.toZModPow d z)
    (hb : ∀ j : ℕ, (normalizedOddDoubleFactorial (e + j + 1) : ZMod (2 ^ d)) =
      PadicInt.toZModPow d w) :
    (2 : ℤ_[2]) ^ d ∣ (unstableBits e d : ℤ_[2]) + -(z * w) - (stableBits (e + 1) d : ℤ_[2]) := by
  let c := PadicInt.toZModPow d z * PadicInt.toZModPow d w
  let q (j : ℕ) : ℤ := (oddFactorial (e + j) : ℤ) / (2 : ℤ) ^ (e + 1)
  have hq (j : ℕ) : (q j : ZMod (2 ^ d)) = (q 0 : ZMod (2 ^ d)) + (2 ^ j - 1) * c := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hs : q (j + 1) =
          q j + 2 ^ j * oddFactorial (e + j) * normalizedOddDoubleFactorial (e + j + 1) :=
        oddFactorial_div_succ e j he
      rw [hs]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
        ha, hb, ih, pow_succ, c]
      ring
  have hpow : (2 : ZMod (2 ^ d)) ^ d = 0 := by
    exact_mod_cast ZMod.natCast_self (2 ^ d)
  have hcast (j : ℕ) : (q j : ZMod (2 ^ d)) =
      ((oddFactorial (e + j) / 2 ^ (e + 1) : ℕ) : ZMod (2 ^ d)) := by
    rw [← Int.cast_natCast, Int.natCast_ediv, Nat.cast_pow, Nat.cast_ofNat]
  apply (reduction_eq_iff d _ _).mp
  rw [map_add, map_neg, map_mul, map_natCast, map_natCast, unstableBits_eq, stableBits_eq,
    show e + 1 + d - 1 = e + d by omega, ZMod.natCast_mod, ZMod.natCast_mod]
  simpa only [hpow, zero_sub, neg_mul, one_mul, hcast, Nat.add_zero, c] using (hq d).symm

/--
**A 2-adic constant relating unstable and stable bits.** Write
$\mathrm{od}(n)$ for the odd part of a natural number $n$, and for natural numbers $d$ and $e$ let
$\mathrm{uns}(e, d) = \lfloor \mathrm{od}((2^e)!) / 2^{e+1} \rfloor \bmod 2^d$ and
$\mathrm{stab}(e + 1, d) = \lfloor \mathrm{od}((2^{e+d})!) / 2^{e+1} \rfloor \bmod 2^d$. There is a
2-adic integer $K$ such that for all natural numbers $d < e$, $2^d$ divides
$\mathrm{uns}(e, d) + K - \mathrm{stab}(e + 1, d)$ in $\mathbb{Z}_2$.

Source: Donald M. Davis, *Some 2-adic Integers Related to the Odd Part of 2^e!*, Journal of Integer
Sequences 29 (2026), Article 26.3.1, Theorem 1.
-/
public theorem exists_twoAdic_unstable_add_eq_stable :
    ∃ K : ℤ_[2], ∀ d e : ℕ, d < e →
      (2 : ℤ_[2]) ^ d ∣ (unstableBits e d : ℤ_[2]) + K - (stableBits (e + 1) d : ℤ_[2]) := by
  let f (n : ℕ) : ℤ := oddFactorial (max 2 n)
  have hf (n : ℕ) : (2 : ℤ) ^ n ∣ f (n + 1) - f n :=
    oddFactorial_dvd_sub (le_max_left _ _) (max_le_max le_rfl (Nat.le_succ _))
      ((le_max_right _ _).trans (Nat.le_succ _))
  let z : ℤ_[2] := PadicInt.ofIntSeq f (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub f 2 hf)
  have hz (d : ℕ) : PadicInt.toZModPow d z = (f d : ZMod (2 ^ d)) :=
    PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f 2 hf d
  obtain ⟨w, hw⟩ := exists_twoAdic_oddDoubleFactorial_limit
  refine ⟨-(z * w), fun d e hde ↦ ?_⟩
  by_cases hd : d = 0
  · subst d
    simp
  have he : 2 ≤ e := by omega
  apply unstable_add_neg_mul_congr z w d e he
  · intro j
    rw [hz]
    symm
    rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow, Nat.cast_ofNat]
    exact oddFactorial_dvd_sub (a := max 2 d) (le_max_left _ _) (by omega) (by omega)
  · intro j
    have h : (2 : ℤ_[2]) ^ d ∣ w - (normalizedOddDoubleFactorial (e + j + 1) : ℤ_[2]) :=
      (pow_dvd_pow _ (by omega : d ≤ e + j + 1 - 1)).trans (hw _ (by omega))
    simpa only [map_intCast] using ((reduction_eq_iff d _ _).mpr h).symm


/--
**Normalized difference of odd parts of dyadic factorials.** Write $\mathrm{od}(n)$ for the odd
part of $n$, $(2^e-1)!!$ for the product of the odd numbers from $1$ to $2^e-1$, and
$\lfloor x \rfloor$ for the floor of $x$; congruences are taken in the $2$-adic integers
$\mathbb{Z}_2$. Let $z, w \in \mathbb{Z}_2$ satisfy $z \equiv \mathrm{od}((2^{e-1})!) \pmod{2^e}$
for every $e \ge 3$ and $w \equiv \lfloor ((2^e-1)!! - 1)/2^e \rfloor \pmod{2^{e-1}}$ for every
$e \ge 3$. Then for every $e \ge 3$,
$$\lfloor (\mathrm{od}((2^e)!) - \mathrm{od}((2^{e-1})!))/2^e \rfloor \equiv zw \pmod{2^{e-1}}.$$

Source: Donald M. Davis, *Some 2-adic Integers Related to the Odd Part of 2^e!*, Journal of Integer
Sequences 29 (2026), Article 26.3.1, Theorem 12.
-/
public theorem oddPart_factorial_difference_congr_product
    (z w : ℤ_[2])
    (hz : ∀ e : ℕ, 3 ≤ e →
      (2 : ℤ_[2]) ^ e ∣ z - (oddPart (Nat.factorial (2 ^ (e - 1))) : ℤ_[2]))
    (hw : ∀ e : ℕ, 3 ≤ e →
      (2 : ℤ_[2]) ^ (e - 1) ∣ w -
        (↑(((oddDoubleFactorial e : ℤ) - 1) / (2 : ℤ) ^ e) : ℤ_[2]))
    (e : ℕ) (he : 3 ≤ e) :
    (2 : ℤ_[2]) ^ (e - 1) ∣
      (↑(((oddPart (Nat.factorial (2 ^ e)) : ℤ) -
          (oddPart (Nat.factorial (2 ^ (e - 1))) : ℤ)) / (2 : ℤ) ^ e) : ℤ_[2]) - z * w := by
  let A := oddFactorial (e - 1)
  let B := normalizedOddDoubleFactorial e
  have hstep : oddFactorial e = A * oddDoubleFactorial e := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ e)] using oddFactorial_succ (e - 1)
  -- Cancel the exact division in the integers, before casting to the 2-adic integers.
  have hfactor : ((oddFactorial e : ℤ) - (A : ℤ)) / (2 : ℤ) ^ e = (A : ℤ) * B := by
    rw [hstep, Nat.cast_mul, ← mul_sub_one]
    rw [show (oddDoubleFactorial e : ℤ) - 1 = (2 : ℤ) ^ e * B from
      (Int.mul_ediv_cancel' (oddDoubleFactorial_normalized_congr e he).1).symm,
      mul_left_comm, Int.mul_ediv_cancel_left _ (by positivity)]
  change _ ∣ (↑(((oddFactorial e : ℤ) - (A : ℤ)) / (2 : ℤ) ^ e) : ℤ_[2]) - z * w
  rw [hfactor, Int.cast_mul, Int.cast_natCast]
  have hz' : (2 : ℤ_[2]) ^ (e - 1) ∣ z - (A : ℤ_[2]) :=
    (pow_dvd_pow _ (Nat.sub_le e 1)).trans (hz e he)
  have hw' : (2 : ℤ_[2]) ^ (e - 1) ∣ w - (B : ℤ_[2]) := hw e he
  rw [show (A : ℤ_[2]) * (B : ℤ_[2]) - z * w =
    -((z - (A : ℤ_[2])) * w + (A : ℤ_[2]) * (w - (B : ℤ_[2]))) by ring]
  exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left hz' _) (dvd_mul_of_dvd_right hw' _))

/--
**The unstable translation constant equals $-zw$.** Write $\operatorname{od}(n)$ for the odd part
of a natural number $n$, $(2^e-1)!!$ for the product of the odd numbers from $1$ to $2^e-1$,
$\operatorname{uns}(e,d) = \lfloor \operatorname{od}((2^e)!)/2^{e+1} \rfloor \bmod 2^d$ and
$\operatorname{stab}(e+1,d) = \lfloor \operatorname{od}((2^{e+d})!)/2^{e+1} \rfloor \bmod 2^d$.
Let $K$, $z$ and $w$ be $2$-adic integers such that, with congruences in $\mathbb{Z}_2$,
$\operatorname{uns}(e,d) + K \equiv \operatorname{stab}(e+1,d) \pmod{2^d}$ for all natural
numbers $d < e$, $z \equiv \operatorname{od}((2^{e-1})!) \pmod{2^e}$ for all $e \ge 3$, and
$w \equiv \lfloor ((2^e-1)!! - 1)/2^e \rfloor \pmod{2^{e-1}}$ for all $e \ge 3$. Then $K = -zw$.

The three hypotheses are the defining properties of $K$ (Theorem 1), $z$ (Corollary 8) and $w$
(the definition after Corollary 10).

Source: Donald M. Davis, *Some 2-adic Integers Related to the Odd Part of 2^e!*, Journal of Integer
Sequences 29 (2026), Article 26.3.1, Theorem 14.
-/
public theorem unstable_translation_eq_neg_product
    (K z w : ℤ_[2])
    (hK : ∀ d e : ℕ, d < e →
      (2 : ℤ_[2]) ^ d ∣ (unstableBits e d : ℤ_[2]) + K - (stableBits (e + 1) d : ℤ_[2]))
    (hz : ∀ e : ℕ, 3 ≤ e →
      (2 : ℤ_[2]) ^ e ∣ z - (oddPart (Nat.factorial (2 ^ (e - 1))) : ℤ_[2]))
    (hw : ∀ e : ℕ, 3 ≤ e →
      (2 : ℤ_[2]) ^ (e - 1) ∣ w -
        (↑(((oddDoubleFactorial e : ℤ) - 1) / (2 : ℤ) ^ e) : ℤ_[2])) :
    K = -z * w := by
  apply PadicInt.ext_of_toZModPow.mp
  intro d
  let e := d + 2
  have ha (j : ℕ) : (oddFactorial (e + j) : ZMod (2 ^ d)) = PadicInt.toZModPow d z := by
    have h := (pow_dvd_pow (2 : ℤ_[2]) (show d ≤ e + j + 1 by dsimp [e]; omega)).trans
      (hz (e + j + 1) (by dsimp [e]; omega))
    simpa only [map_natCast, Nat.add_sub_cancel] using ((reduction_eq_iff d _ _).mpr h).symm
  have hb (j : ℕ) : (normalizedOddDoubleFactorial (e + j + 1) : ZMod (2 ^ d)) =
      PadicInt.toZModPow d w := by
    have h := (pow_dvd_pow (2 : ℤ_[2]) (show d ≤ e + j + 1 - 1 by dsimp [e]; omega)).trans
      (hw (e + j + 1) (by dsimp [e]; omega))
    simpa only [map_intCast] using ((reduction_eq_iff d _ _).mpr h).symm
  have h₁ := (reduction_eq_iff d _ _).mpr (hK d e (by dsimp [e]; omega))
  have h₂ := (reduction_eq_iff d _ _).mpr
    (unstable_add_neg_mul_congr z w d e (by dsimp [e]; omega) ha hb)
  rw [map_add] at h₁ h₂
  simpa only [neg_mul] using add_left_cancel (h₁.trans h₂.symm)

end MetaMathlibExt
