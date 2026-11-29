/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Rat.SumsOfQuaternionicSemilocalRings
public import MathlibExt.Algebra.Quaternion.RamifiedPrimesModEight

/-!
# Koenigsmann's Proposition 10: the rings $R$ by the class of $p$ modulo $8$

J. Koenigsmann's Definition 9 sets $\mathbb{P}(p) = \{\ell \mid v_\ell(p)$ odd$\}$ and
$\mathbb{P}^{[k]}(p) = \{\ell \in \mathbb{P}(p) \mid \ell \equiv k \pmod 8\}$
(`Rat.oddValuationPrimes`, `Rat.oddValuationPrimesMod`); "$p \equiv k \pmod{8\mathbb{Z}_{(2)}}$" is
`Rat.ModEightTwoAdic p k`. His Proposition 10 computes the sets $R$ of Definition 7 as semilocal
rings $\bigcap_\ell \mathbb{Z}_{(\ell)}$ (`Rat.integralAtPrimes`), with
$\mathbb{Z}_{(\ell)} = \{t \mid |t|_\ell \le 1\}$ (`Rat.integralAtPrimes_singleton`):

* (a) $\mathbb{Z}_{(2)} = T_{3,3} + T_{2,5}$ (`Rat.reducedTraceSumSet_three_three_add_two_five`);
* (b) for $k = 3, 5, 7$: $R^{[k]}_p = \bigcap_{\ell \in \mathbb{P}^{[k]}(p)} \mathbb{Z}_{(\ell)}$ if
  $p \equiv k \pmod{8\mathbb{Z}_{(2)}}$ (`Rat.koenigsmannR3_eq_of_modEightTwoAdic`, …), and in any
  case for $p \neq 0$ it is that ring or
  $\bigcap_{\ell \in \mathbb{P}^{[k]}(p) \cup \{2\}} \mathbb{Z}_{(\ell)}$
  (`Rat.koenigsmannR3_eq_or`, …); for a prime $p \equiv k \pmod 8$, $R^{[k]}_p = \mathbb{Z}_{(p)}$
  (`Rat.koenigsmannR3_natCast_prime`, …);
* (c) for $p \equiv 1$, $q \equiv 3 \pmod{8\mathbb{Z}_{(2)}}$,
  $R^{[1]}_{p,q} = \bigcap_{\ell \in \Delta_{-2p,q} \cap \Delta_{2p,q}} \mathbb{Z}_{(\ell)}$
  (`Rat.koenigsmannR1_eq_of_modEightTwoAdic`); for primes $p \equiv 1$, $q \equiv 3 \pmod 8$ with
  $\left(\frac{p}{q}\right) = -1$, $R^{[1]}_{p,q} = \mathbb{Z}_{(p)}$
  (`Rat.koenigsmannR1_natCast_prime`).

Each part composes Remark 8(a) (`Rat.koenigsmannR3_eq`, …) with the Hilbert-symbol computations of
`MathlibExt.Algebra.Quaternion.RamifiedPrimesModEight`.

Reference: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Definition 9 and Proposition 10,
p. 9, with the proof, pp. 9–10.
-/

set_option autoImplicit false

@[expose] public section

open scoped Pointwise

namespace Rat

/-- **$\bigcap_{\ell \in \{\ell_0\}} \mathbb{Z}_{(\ell)} = \mathbb{Z}_{(\ell_0)}$.** For a prime
$\ell_0$, `Rat.integralAtPrimes {ℓ₀}` is the set of rationals $t$ with $|t|_{\ell_0} \le 1$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Proposition 10(a), p. 9:
"$T_{3,3} + T_{2,5} = \bigcap_{l \in \Delta_{3,3} \cap \Delta_{2,5}} \mathbb{Z}_{(l)} =
\mathbb{Z}_{(2)}$". -/
theorem integralAtPrimes_singleton (ℓ : Nat.Primes) :
    integralAtPrimes {ℓ} = {t : ℚ | padicNorm (ℓ : ℕ) t ≤ 1} := by
  ext t
  simp [integralAtPrimes]

/-- A rational congruent to an odd integer modulo $8\mathbb{Z}_{(2)}$ is nonzero. -/
private theorem ne_zero_of_modEightTwoAdic {p : ℚ} {k : ℤ} (hk : Odd k)
    (h : ModEightTwoAdic p k) : p ≠ 0 := by
  rintro rfl
  have h1 : padicNorm 2 ((-k : ℤ) : ℚ) = 1 := by
    refine (padicNorm.int_eq_one_iff (-k)).2 fun hd => ?_
    exact Int.not_even_iff_odd.2 hk (even_iff_two_dvd.2 (dvd_neg.1 (by exact_mod_cast hd)))
  unfold ModEightTwoAdic at h
  rw [zero_sub, ← Int.cast_neg, h1] at h
  norm_num at h

/-- A natural number with residue $k$ modulo $8$ is congruent to $k$ modulo $8\mathbb{Z}_{(2)}$. -/
private theorem modEightTwoAdic_natCast {n k : ℕ} (h : n % 8 = k) : ModEightTwoAdic n k := by
  unfold ModEightTwoAdic
  obtain ⟨m, rfl⟩ : ∃ m, n = k + 8 * m := ⟨n / 8, by omega⟩
  have e : ((k + 8 * m : ℕ) : ℚ) - ((k : ℤ) : ℚ) = ((8 * m : ℕ) : ℤ) := by
    push_cast
    ring
  rw [e]
  have hd : ((2 : ℕ) : ℤ) ^ 3 ∣ ((8 * m : ℕ) : ℤ) := ⟨m, by push_cast; ring⟩
  have := padicNorm.dvd_iff_norm_le.1 hd
  push_cast at this ⊢
  refine this.trans_eq ?_
  norm_num

/-- $\mathbb{P}^{[k]}(p) = \{p\}$ for a prime $p \equiv k \pmod 8$. -/
private theorem oddValuationPrimesMod_natCast_prime {k : ℕ} (p : Nat.Primes)
    (hp : (p : ℕ) % 8 = k % 8) : oddValuationPrimesMod k ((p : ℕ) : ℚ) = {p} := by
  ext ℓ
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.prop⟩
  have : Fact (p : ℕ).Prime := ⟨p.prop⟩
  rw [mem_oddValuationPrimesMod, Set.mem_singleton_iff]
  rcases eq_or_ne ℓ p with rfl | h
  · simp [padicValRat.self ℓ.prop.one_lt, hp]
  · have h' : (ℓ : ℕ) ≠ p := fun e => h (Subtype.ext e)
    rw [padicValRat.of_nat, multiplicity_primes h']
    simp [h]

/-- A set of primes whose part away from $2$ is $P$ is $P$ or $P \cup \{2\}$. -/
private theorem eq_or_eq_union_of_diff {S P : Set Nat.Primes} {x : Nat.Primes}
    (h : S \ {x} = P) : S = P ∨ S = P ∪ {x} := by
  by_cases hx : x ∈ S
  · exact Or.inr (by rw [← h, Set.sdiff_union_self, Set.union_eq_left.2
      (Set.singleton_subset_iff.2 hx)])
  · exact Or.inl (by rw [← h, Set.sdiff_singleton_eq_self hx])

/-! ### Proposition 10(a) -/

/-- **Koenigsmann's Proposition 10(a).** $\mathbb{Z}_{(2)} = T_{3,3} + T_{2,5}$: the sum is the set
of rationals $t$ with $|t|_2 \le 1$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Proposition 10(a), p. 9:
"$\mathbb{Z}_{(2)} = T_{3,3} + T_{2,5}$", with its proof, p. 9: "By Observation 5,
$\Delta_{3,3} = \{2, 3\}$ and $\Delta_{2,5} = \{2, 5\}$, hence, by Remark 8(a),
$T_{3,3} + T_{2,5} = \bigcap_{l \in \Delta_{3,3} \cap \Delta_{2,5}} \mathbb{Z}_{(l)} =
\mathbb{Z}_{(2)}$". -/
theorem reducedTraceSumSet_three_three_add_two_five :
    reducedTraceSumSet 3 3 + reducedTraceSumSet 2 5 = {t : ℚ | padicNorm 2 t ≤ 1} := by
  rw [reducedTraceSumSet_add_reducedTraceSumSet (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (Or.inl (by norm_num)), quaternionRamifiedPrimes_three_three_inter_two_five]
  exact integralAtPrimes_singleton _

/-! ### Proposition 10(b) -/

/-- **Koenigsmann's Proposition 10(b), $k = 3$.** If $p \equiv 3 \pmod{8\mathbb{Z}_{(2)}}$, then
$R^{[3]}_p = \bigcap_{\ell \in \mathbb{P}^{[3]}(p)} \mathbb{Z}_{(\ell)}$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Proposition 10(b), p. 9: "Suppose
that $k = 3, 5$ or $7$. Then, for $p \in \mathbb{Q}^\times$,
$R^{[k]}_p = \bigcap_{l \in \mathbb{P}^{[k]}(p)} \mathbb{Z}_{(l)}$ if $p \equiv k$
( mod $8\mathbb{Z}_{(2)}$)", with its proof, p. 10: "so
$\Delta_{-1,-p} \cap \Delta_{2,-p} = \mathbb{P}^{[3]}(p)$, and, by Remark 8(a), $R^{[3]}_p :=
T_{-1,-p} + T_{2,-p} = \bigcap_{l \in \Delta_{-1,-p} \cap \Delta_{2,-p}} \mathbb{Z}_{(l)} =
\bigcap_{l \in \mathbb{P}^{[3]}(p)} \mathbb{Z}_{(l)}$". -/
theorem koenigsmannR3_eq_of_modEightTwoAdic {p : ℚ} (h : ModEightTwoAdic p 3) :
    koenigsmannR3 p = integralAtPrimes (oddValuationPrimesMod 3 p) := by
  rw [koenigsmannR3_eq (ne_zero_of_modEightTwoAdic (by decide) h),
    quaternionRamifiedPrimes_modEight_three h]

/-- **Koenigsmann's Proposition 10(b), $k = 5$.** If $p \equiv 5 \pmod{8\mathbb{Z}_{(2)}}$, then
$R^{[5]}_p = \bigcap_{\ell \in \mathbb{P}^{[5]}(p)} \mathbb{Z}_{(\ell)}$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Proposition 10(b), p. 9, with its
proof, p. 10: "If $p \equiv 5$ ( mod $8\mathbb{Z}_{(2)}$) then […] so
$\Delta_{-2,-p} \cap \Delta_{2,-p} = \mathbb{P}^{[5]}(p)$, and $R^{[5]}_p := […] =
\bigcap_{l \in \Delta_{-2,-p} \cap \Delta_{2,-p}} \mathbb{Z}_{(l)} =
\bigcap_{l \in \mathbb{P}^{[5]}(p)} \mathbb{Z}_{(l)}$". -/
theorem koenigsmannR5_eq_of_modEightTwoAdic {p : ℚ} (h : ModEightTwoAdic p 5) :
    koenigsmannR5 p = integralAtPrimes (oddValuationPrimesMod 5 p) := by
  rw [koenigsmannR5_eq (ne_zero_of_modEightTwoAdic (by decide) h),
    quaternionRamifiedPrimes_modEight_five h]

/-- **Koenigsmann's Proposition 10(b), $k = 7$.** If $p \equiv 7 \pmod{8\mathbb{Z}_{(2)}}$, then
$R^{[7]}_p = \bigcap_{\ell \in \mathbb{P}^{[7]}(p)} \mathbb{Z}_{(\ell)}$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Proposition 10(b), p. 9, with its
proof, p. 10: "Finally, if $p \equiv 7$ ( mod $8\mathbb{Z}_{(2)}$) then […] so
$\Delta_{-1,-p} \cap \Delta_{-2,p} = \mathbb{P}^{[7]}(p)$, and $R^{[7]}_p := […] =
\bigcap_{l \in \Delta_{-1,-p} \cap \Delta_{-2,p}} \mathbb{Z}_{(l)} =
\bigcap_{l \in \mathbb{P}^{[7]}(p)} \mathbb{Z}_{(l)}$". -/
theorem koenigsmannR7_eq_of_modEightTwoAdic {p : ℚ} (h : ModEightTwoAdic p 7) :
    koenigsmannR7 p = integralAtPrimes (oddValuationPrimesMod 7 p) := by
  rw [koenigsmannR7_eq (ne_zero_of_modEightTwoAdic (by decide) h),
    quaternionRamifiedPrimes_modEight_seven h]

/-- **Koenigsmann's Proposition 10(b), $k = 3$, any class.** For $p \in \mathbb{Q}^\times$,
$R^{[3]}_p$ is $\bigcap_{\ell \in \mathbb{P}^{[3]}(p)} \mathbb{Z}_{(\ell)}$ or
$\bigcap_{\ell \in \mathbb{P}^{[3]}(p) \cup \{2\}} \mathbb{Z}_{(\ell)}$. This covers the case
"otherwise" of the source, and holds for every $p \neq 0$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Proposition 10(b), p. 9:
"$R^{[k]}_p = \bigcap_{l \in \mathbb{P}^{[k]}(p)} \mathbb{Z}_{(l)}$ or
$\bigcap_{l \in \mathbb{P}^{[k]}(p) \cup \{2\}} \mathbb{Z}_{(l)}$ otherwise", with its proof,
p. 10: "If $p \not\equiv 3$ ( mod $8\mathbb{Z}_{(2)}$), the only possible additional prime is
$2$". -/
theorem koenigsmannR3_eq_or {p : ℚ} (hp : p ≠ 0) :
    koenigsmannR3 p = integralAtPrimes (oddValuationPrimesMod 3 p) ∨
      koenigsmannR3 p =
        integralAtPrimes (oddValuationPrimesMod 3 p ∪ {⟨2, Nat.prime_two⟩}) := by
  rw [koenigsmannR3_eq hp]
  exact (eq_or_eq_union_of_diff (quaternionRamifiedPrimes_modEight_three_diff_two hp)).imp
    (congrArg integralAtPrimes) (congrArg integralAtPrimes)

/-- **Koenigsmann's Proposition 10(b), $k = 5$, any class.** For $p \in \mathbb{Q}^\times$,
$R^{[5]}_p$ is $\bigcap_{\ell \in \mathbb{P}^{[5]}(p)} \mathbb{Z}_{(\ell)}$ or
$\bigcap_{\ell \in \mathbb{P}^{[5]}(p) \cup \{2\}} \mathbb{Z}_{(\ell)}$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Proposition 10(b), p. 9, with its
proof, p. 10: "Again, the prime $2$ (and no other prime) may or may not enter if
$p \not\equiv 5$ ( mod $8\mathbb{Z}_{(2)}$)". -/
theorem koenigsmannR5_eq_or {p : ℚ} (hp : p ≠ 0) :
    koenigsmannR5 p = integralAtPrimes (oddValuationPrimesMod 5 p) ∨
      koenigsmannR5 p =
        integralAtPrimes (oddValuationPrimesMod 5 p ∪ {⟨2, Nat.prime_two⟩}) := by
  rw [koenigsmannR5_eq hp]
  exact (eq_or_eq_union_of_diff (quaternionRamifiedPrimes_modEight_five_diff_two hp)).imp
    (congrArg integralAtPrimes) (congrArg integralAtPrimes)

/-- **Koenigsmann's Proposition 10(b), $k = 7$, any class.** For $p \in \mathbb{Q}^\times$,
$R^{[7]}_p$ is $\bigcap_{\ell \in \mathbb{P}^{[7]}(p)} \mathbb{Z}_{(\ell)}$ or
$\bigcap_{\ell \in \mathbb{P}^{[7]}(p) \cup \{2\}} \mathbb{Z}_{(\ell)}$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Proposition 10(b), p. 9, with its
proof, p. 10: "As before, $2$ may enter if $p \not\equiv 7$ ( mod $8\mathbb{Z}_{(2)}$)". -/
theorem koenigsmannR7_eq_or {p : ℚ} (hp : p ≠ 0) :
    koenigsmannR7 p = integralAtPrimes (oddValuationPrimesMod 7 p) ∨
      koenigsmannR7 p =
        integralAtPrimes (oddValuationPrimesMod 7 p ∪ {⟨2, Nat.prime_two⟩}) := by
  rw [koenigsmannR7_eq hp]
  exact (eq_or_eq_union_of_diff (quaternionRamifiedPrimes_modEight_seven_diff_two hp)).imp
    (congrArg integralAtPrimes) (congrArg integralAtPrimes)

/-- **Koenigsmann's Proposition 10(b), $k = 3$, for a prime.** If $p$ is a prime with
$p \equiv 3 \pmod 8$, then $R^{[3]}_p = \mathbb{Z}_{(p)}$, the rationals $t$ with $|t|_p \le 1$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Proposition 10(b), p. 9: "In
particular, if $p$ is a prime and $p \equiv k \bmod 8$ then $\mathbb{Z}_{(p)} = R^{[k]}_p$". -/
theorem koenigsmannR3_natCast_prime (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3) :
    koenigsmannR3 p = {t : ℚ | padicNorm p t ≤ 1} := by
  rw [koenigsmannR3_eq_of_modEightTwoAdic (modEightTwoAdic_natCast hp),
    oddValuationPrimesMod_natCast_prime ⟨p, Fact.out⟩ hp]
  exact integralAtPrimes_singleton _

/-- **Koenigsmann's Proposition 10(b), $k = 5$, for a prime.** If $p$ is a prime with
$p \equiv 5 \pmod 8$, then $R^{[5]}_p = \mathbb{Z}_{(p)}$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Proposition 10(b), p. 9: "In
particular, if $p$ is a prime and $p \equiv k \bmod 8$ then $\mathbb{Z}_{(p)} = R^{[k]}_p$". -/
theorem koenigsmannR5_natCast_prime (p : ℕ) [Fact p.Prime] (hp : p % 8 = 5) :
    koenigsmannR5 p = {t : ℚ | padicNorm p t ≤ 1} := by
  rw [koenigsmannR5_eq_of_modEightTwoAdic (modEightTwoAdic_natCast hp),
    oddValuationPrimesMod_natCast_prime ⟨p, Fact.out⟩ hp]
  exact integralAtPrimes_singleton _

/-- **Koenigsmann's Proposition 10(b), $k = 7$, for a prime.** If $p$ is a prime with
$p \equiv 7 \pmod 8$, then $R^{[7]}_p = \mathbb{Z}_{(p)}$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Proposition 10(b), p. 9: "In
particular, if $p$ is a prime and $p \equiv k \bmod 8$ then $\mathbb{Z}_{(p)} = R^{[k]}_p$". -/
theorem koenigsmannR7_natCast_prime (p : ℕ) [Fact p.Prime] (hp : p % 8 = 7) :
    koenigsmannR7 p = {t : ℚ | padicNorm p t ≤ 1} := by
  rw [koenigsmannR7_eq_of_modEightTwoAdic (modEightTwoAdic_natCast hp),
    oddValuationPrimesMod_natCast_prime ⟨p, Fact.out⟩ hp]
  exact integralAtPrimes_singleton _

/-! ### Proposition 10(c) -/

/-- **Koenigsmann's Proposition 10(c).** For $p, q \in \mathbb{Q}$ with
$p \equiv 1 \pmod{8\mathbb{Z}_{(2)}}$ and $q \equiv 3 \pmod{8\mathbb{Z}_{(2)}}$ (so $p, q \neq 0$),
$R^{[1]}_{p,q} = \bigcap_{\ell \in \mathbb{P}(p,q)} \mathbb{Z}_{(\ell)}$ with
$\mathbb{P}(p, q) = \Delta_{-2p,q} \cap \Delta_{2p,q}$; the prime $2$ is not in $\mathbb{P}(p, q)$
(`Rat.two_notMem_quaternionRamifiedPrimes_neg_two_mul`).

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Proposition 10(c), p. 9: "For
$p, q \in \mathbb{Q}^\times$ with $p \equiv 1$ ( mod $8\mathbb{Z}_{(2)}$) and $q \equiv 3$
( mod $8\mathbb{Z}_{(2)}$), $R^{[1]}_{p,q} = \bigcap_{l \in \mathbb{P}(p,q)} \mathbb{Z}_{(l)}$ where
$\mathbb{P}(p, q) := \Delta_{-2p,q} \cap \Delta_{2p,q}$", with its proof, p. 10: "The first
statement is immediate from Remark 8(a)". -/
theorem koenigsmannR1_eq_of_modEightTwoAdic {p q : ℚ} (hp : ModEightTwoAdic p 1)
    (hq : ModEightTwoAdic q 3) :
    koenigsmannR1 p q =
      integralAtPrimes
        (quaternionRamifiedPrimes (-2 * p) q ∩ quaternionRamifiedPrimes (2 * p) q) :=
  koenigsmannR1_eq (ne_zero_of_modEightTwoAdic (by decide) hp)
    (ne_zero_of_modEightTwoAdic (by decide) hq)

/-- **Koenigsmann's Proposition 10(c) for primes.** If $p$ is a prime $\equiv 1 \pmod 8$ and $q$
is a prime $\equiv 3 \pmod 8$ with $\left(\frac{p}{q}\right) = -1$, then
$R^{[1]}_{p,q} = \mathbb{Z}_{(p)}$, the rationals $t$ with $|t|_p \le 1$: here
$\Delta_{-2p,q} \cap \Delta_{2p,q} = \{p\}$
(`Rat.quaternionRamifiedPrimes_neg_two_mul_inter_two_mul`).

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Proposition 10(c), p. 9: "In
particular, if $p$ is a prime $\equiv 1 \bmod 8$ and $q$ is a prime $\equiv 3 \bmod 8$ with
$\left(\frac{p}{q}\right) = -1$ then $\mathbb{Z}_{(p)} = R^{[1]}_{p,q}$", with its proof, p. 10:
"by quadratic reciprocity". -/
theorem koenigsmannR1_natCast_prime (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p % 8 = 1)
    (hq : q % 8 = 3) (hpq : legendreSym q p = -1) :
    koenigsmannR1 p q = {t : ℚ | padicNorm p t ≤ 1} := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero
  rw [koenigsmannR1_eq hp0 hq0, quaternionRamifiedPrimes_neg_two_mul_inter_two_mul
    ⟨p, Fact.out⟩ ⟨q, Fact.out⟩ hp hq ((legendreSym.eq_neg_one_iff q).1 hpq)]
  exact integralAtPrimes_singleton _

end Rat
