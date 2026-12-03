/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import MathlibExt.NumberTheory.OddPartFactorialTwoAdic
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# A 2-adic limit of normalized odd double factorials

This module proves the existence of a 2-adic integer `w` with `w ≡ ((2^e - 1)!! - 1) / 2^e`
modulo `2^(e-1)` for every `e ≥ 3`. The same completeness argument gives a 2-adic integer `z`
congruent to the odd part of `(2^(e-1))!` modulo `2^e` for every `e ≥ 3`.

## References

* Donald M. Davis, *Some 2-adic Integers Related to the Odd Part of 2^e!*, Journal of Integer
  Sequences 29 (2026), Article 26.3.1, Corollaries 7–8 and 10 (p. 5), and Definition 11 (p. 6).
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Davis/davis9.pdf
* Donald M. Davis, *Binomial Coefficients Involving Infinite Powers of Primes*, American
  Mathematical Monthly 121 (2014), pp. 734–737, the earlier construction of the odd-part limit.
-/

namespace MetaMathlibExt

@[expose] public section

-- Index by precision and repeat the first term until the first constrained precision.
private theorem exists_limit_of_consecutive_dvd (a : ℕ → ℤ) (d : ℕ) (hd : d ≤ 1)
    (hstep : ∀ e, 3 ≤ e → (2 : ℤ) ^ (e - d) ∣ a e - a (e + 1)) :
    ∃ z : ℤ_[2], ∀ e, 3 ≤ e → (2 : ℤ_[2]) ^ (e - d) ∣ z - (a e : ℤ_[2]) := by
  let f (i : ℕ) := a (max 3 (i + d))
  have hf (i : ℕ) : (2 : ℤ) ^ i ∣ f (i + 1) - f i := by
    by_cases hi : 3 ≤ i + d
    · have hj : 3 ≤ i + 1 + d := by omega
      simp only [f, max_eq_right hi, max_eq_right hj]
      rw [Nat.add_right_comm i 1 d]
      simpa only [Nat.add_sub_cancel] using dvd_sub_comm.mp (hstep (i + d) hi)
    · simp [f, max_eq_left (show i + 1 + d ≤ 3 by omega),
        max_eq_left (show i + d ≤ 3 by omega)]
  let z := PadicInt.ofIntSeq f (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub f 2 hf)
  refine ⟨z, fun e he => ?_⟩
  have hfe : f (e - d) = a e := by
    simp only [f, Nat.sub_add_cancel (show d ≤ e by omega), max_eq_right he]
  have hz : (PadicInt.toZModPow (p := 2) (e - d)) z = (f (e - d) : ZMod (2 ^ (e - d))) :=
    PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f 2 hf (e - d)
  have hker : z - (a e : ℤ_[2]) ∈ RingHom.ker (PadicInt.toZModPow (p := 2) (e - d)) := by
    rw [RingHom.mem_ker, map_sub, map_intCast, hz, hfe, sub_self]
  simpa only [PadicInt.ker_toZModPow, Ideal.mem_span_singleton, Nat.cast_ofNat] using hker

/--
**A 2-adic limit of normalized odd double factorials.** Write $(2^e - 1)!!$ for the product of
the odd natural numbers from $1$ to $2^e - 1$. There is a 2-adic integer $w$ such that for every
natural number $e \ge 3$, $2^{e-1}$ divides $w - \lfloor ((2^e - 1)!! - 1) / 2^e \rfloor$ in
$\mathbb{Z}_2$.

For $e \ge 3$ the division is exact. The paper writes $e \ge 2$, but at $e = 2$ the quotient
$(3 - 1)/4$ is not an integer.

Source: Donald M. Davis, *Some 2-adic Integers Related to the Odd Part of 2^e!*, Journal of Integer
Sequences 29 (2026), Article 26.3.1, Definition after Corollary 10.
-/
public theorem exists_twoAdic_oddDoubleFactorial_limit :
    ∃ w : ℤ_[2], ∀ e : ℕ, 3 ≤ e →
      (2 : ℤ_[2]) ^ (e - 1) ∣ w -
        (↑(((oddDoubleFactorial e : ℤ) - 1) / (2 : ℤ) ^ e) : ℤ_[2])
    := by
  exact exists_limit_of_consecutive_dvd
    (fun e => ((oddDoubleFactorial e : ℤ) - 1) / (2 : ℤ) ^ e) 1 le_rfl
    (fun e he => (oddDoubleFactorial_normalized_congr e he).2.2)

/--
**A 2-adic limit of the odd parts of $(2^e)!$.** There is a 2-adic integer $z \in \mathbb{Z}_2$
such that $z \equiv \operatorname{od}((2^{e-1})!) \pmod{2^e}$ in $\mathbb{Z}_2$ for every natural
number $e \ge 3$, where $\operatorname{od}(n)$ is the odd part of $n$.

The congruences start at $e = 3$: the one for $e = 2$, $z \equiv 1 \pmod 4$, contradicts the
one for $e = 3$, $z \equiv 3 \pmod 8$.

Source: Donald M. Davis, *Some 2-adic Integers Related to the Odd Part of 2^e!*, Journal of Integer
Sequences 29 (2026), Article 26.3.1, Corollary 8.
-/
public theorem exists_twoAdic_oddPart_factorial_limit :
    ∃ z : ℤ_[2], ∀ e : ℕ, 3 ≤ e →
      (2 : ℤ_[2]) ^ e ∣ z - (oddPart (Nat.factorial (2 ^ (e - 1))) : ℤ_[2]) := by
  have hstep (e : ℕ) (he : 3 ≤ e) : (2 : ℤ) ^ (e - 0) ∣
      (oddPart (Nat.factorial (2 ^ (e - 1))) : ℤ) -
        (oddPart (Nat.factorial (2 ^ (e + 1 - 1))) : ℤ) := by
    simpa only [Nat.sub_zero, Nat.add_sub_cancel] using oddPart_factorial_congr_previous e he
  simpa only [Nat.sub_zero, Int.cast_natCast] using
    exists_limit_of_consecutive_dvd _ 0 (by decide) hstep

end

end MetaMathlibExt
