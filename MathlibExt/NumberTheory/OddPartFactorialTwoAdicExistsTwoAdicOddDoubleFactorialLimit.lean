/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import MathlibExt.NumberTheory.OddPartFactorialTwoAdic
import Mathlib.Algebra.Order.CauSeq.Completion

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

-- Consecutive congruences of increasing precision determine a common 2-adic limit.
private theorem exists_limit_of_consecutive_dvd (a : ℕ → ℤ) (d : ℕ) (hd : d ≤ 1)
    (hstep : ∀ e, 3 ≤ e → (2 : ℤ) ^ (e - d) ∣ a e - a (e + 1)) :
    ∃ z : ℤ_[2], ∀ e, 3 ≤ e → (2 : ℤ_[2]) ^ (e - d) ∣ z - (a e : ℤ_[2]) := by
  have htail (e j : ℕ) (he : 3 ≤ e) (hej : e ≤ j) :
      (2 : ℤ) ^ (e - d) ∣ a j - a e := by
    induction j, hej using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have h := (pow_dvd_pow (2 : ℤ) (Nat.sub_le_sub_right hj d)).trans
        (hstep j (he.trans hj))
      rw [← sub_add_sub_cancel (a (j + 1)) (a j) (a e)]
      exact dvd_add (dvd_sub_comm.mp h) ih
  have hclose (e j k : ℕ) (he : 3 ≤ e) (hej : e ≤ j) (hk : k ≤ e - d) :
      ‖(a j : ℤ_[2]) - (a e : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [← Int.cast_sub]
    simpa only [Nat.cast_ofNat] using
      (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (n := k)).mpr
        ((pow_dvd_pow (2 : ℤ) hk).trans (htail e j he hej))
  let s : ℕ → ℤ_[2] := fun n => (a (n + 3) : ℤ_[2])
  have hcau : IsCauSeq Norm.norm s := by
    intro ε hε
    obtain ⟨K, hK⟩ := PadicInt.exists_pow_neg_lt 2 hε
    refine ⟨K, fun m hm => lt_of_le_of_lt ?_ (by simpa only [Nat.cast_ofNat] using hK)⟩
    exact hclose (K + 3) (m + 3) K (by omega) (by omega) (by omega)
  let f : CauSeq ℤ_[2] Norm.norm := ⟨s, hcau⟩
  refine ⟨CauSeq.lim f, fun e he => ?_⟩
  let r : ℝ := (2 : ℝ) ^ (-((e - d : ℕ) : ℤ))
  have hr : 0 < r := zpow_pos (by norm_num) _
  obtain ⟨i, hi⟩ := CauSeq.equiv_def₃ (CauSeq.equiv_lim f) hr
  let j := max i (e - 3)
  have hnear : ‖CauSeq.lim f - s j‖ ≤ r := by
    rw [norm_sub_rev]
    have happ := hi j (le_max_left i (e - 3)) j le_rfl
    simp only [CauSeq.const_apply] at happ
    exact le_of_lt happ
  have hej : e ≤ j + 3 := by
    have := le_max_right i (e - 3)
    dsimp [j]
    omega
  have hnorm : ‖CauSeq.lim f - (a e : ℤ_[2])‖ ≤ r := by
    rw [← sub_add_sub_cancel (CauSeq.lim f) (s j) (a e : ℤ_[2])]
    exact (PadicInt.nonarchimedean _ _).trans
      (max_le hnear (hclose e (j + 3) (e - d) he hej le_rfl))
  have hiff := PadicInt.norm_le_pow_iff_mem_span_pow (p := 2)
    (CauSeq.lim f - (a e : ℤ_[2])) (e - d)
  simpa only [Ideal.mem_span_singleton, Nat.cast_ofNat] using
    hiff.mp (by simpa only [Nat.cast_ofNat] using hnorm)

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
