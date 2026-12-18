/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Quotient decoding for Chinese-remainder messages

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.11(2a–b), (12.19), pp. 267–268, asks for a
bounded congruence pair and quotient recovery for distinct prime moduli, with $K$ the product
of the $k$ smallest primes. A validated finite search and its exact success criterion for
positive pairwise coprime moduli and arbitrary natural cutoff $K$ are proved here; no
running-time bound is claimed.
-/

public section

namespace MathlibExt.Combinatorics.Coding.ResidueQuotientDecoder

open Finset
open scoped Function

variable {n : ℕ} (p a : Fin n → ℕ)

private theorem moduli_pairwise (h : Pairwise (Nat.Coprime on p)) :
    (List.ofFn (id : Fin n → Fin n)).Pairwise (Nat.Coprime on p) :=
  List.pairwise_ofFn.mpr fun _ _ hij ↦ h hij.ne

/-- **CRT packing.**
Given a finite sequence of pairwise coprime natural moduli $p_i$ and natural representatives
$a_i$, form the Chinese-remainder representative $r$ congruent to each $a_i$ modulo $p_i$. If
all moduli are positive, $r$ lies below their product. The entries $a_i$ need not be reduced.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.11(2), pp. 267–268 (packing of a received word with
entries in $\mathbb{Z}_{p_i}$, for $n\ge2$ distinct primes $p_i$); the exercise does not state it
for other pairwise coprime moduli or for unreduced entries. -/
def pack (h : Pairwise (Nat.Coprime on p)) : ℕ :=
  (Nat.chineseRemainderOfList a p (List.ofFn id) (moduli_pairwise p h)).val

/-- **Canonical packed representative.** For positive pairwise coprime natural moduli and any
received natural representatives, the packed number is below the product of the moduli and agrees
with each received entry modulo its corresponding modulus.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.11(2), pp. 267–268 (the representative in
$\mathbb{Z}_N$, $N=p_1\cdots p_n$, of a received word with entries in $\mathbb{Z}_{p_i}$, for
$n\ge2$ distinct primes $p_1<\dots<p_n$); the exercise does not state it for other pairwise coprime
moduli or for unreduced entries.
-/
theorem pack_spec (hp : ∀ i, 0 < p i) (h : Pairwise (Nat.Coprime on p)) :
    pack p a h < ∏ i, p i ∧ ∀ i, pack p a h ≡ a i [MOD p i] := by
  constructor
  · simpa [pack, List.map_ofFn, List.prod_ofFn] using
      Nat.chineseRemainderOfList_lt_prod a p (List.ofFn id) (moduli_pairwise p h)
        (fun i _ ↦ (hp i).ne')
  · intro i
    exact (Nat.chineseRemainderOfList a p _ (moduli_pairwise p h)).property i (by simp)

/-- **Disagreement product.** For natural numbers $p_1,\dots,p_n$ (the moduli), $a_1,\dots,a_n$
(the received entries) and $m$ (the message), multiply the $p_i$ over the indices $1\le i\le n$
with $m\not\equiv a_i\pmod{p_i}$. If there is no such index (for instance when $n=0$), the result
is the empty product $1$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.11(2), pp. 267–268 (the product in condition (12.19),
for $n$ distinct primes $p_i$, $K$ the product of the $k$ smallest of them for an integer
$1\le k<n$, messages $m<K$ and received entries in $\mathbb{Z}_{p_i}$); the exercise does not state
it for other moduli, for $m\ge K$ or for unreduced entries. -/
def badProduct (m : ℕ) : ℕ := ∏ i ∈ univ.filter (fun i ↦ ¬ m ≡ a i [MOD p i]), p i

/-- **Bounded congruence pair.** For natural $N,K,r$, a pair of naturals $(y,z)$ is admissible
when $y^2<NK$, $z\ge1$, $Kz^2\le N$, and $y\equiv rz\pmod N$. The bound on $y$ is strict; the
bound on $z$ permits equality.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.11(2a–b), pp. 267–268 (states the conditions as
$0\le y<\sqrt{NK}$, $1\le z\le\sqrt{N/K}$ and $y\equiv rz\pmod N$, for $N$ the product of $n$
distinct primes, $K$ the product of the $k$ smallest of them for an integer $1\le k<n$, and $r<N$);
the exercise does not state them for other $N$, $K$ and $r$. -/
abbrev Admissible (N K r y z : ℕ) : Prop :=
  y ^ 2 < N * K ∧ 0 < z ∧ K * z ^ 2 ≤ N ∧ y ≡ r * z [MOD N]

/-- **Witness from the disagreeing positions.**
For a finite (possibly empty) sequence of positive pairwise coprime moduli $p_i$ and received
integers $a_i\ge0$, put $N=\prod_i p_i$ and let $r$ be the Chinese-remainder representative of
the $a_i$: the natural number $r<N$ with $r\equiv a_i\pmod{p_i}$ for every $i$. Given natural
numbers $m<K$, let $B$ be the product of the $p_i$ over those $i$ with $m\not\equiv a_i\pmod{p_i}$.
If $KB^2\le N$, then $y=mB$ and $z=B$ satisfy $y^2<NK$, $z>0$, $Kz^2\le N$, and
$y\equiv rz\pmod N$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.11(2a), p. 267 (existence of such a pair when the
disagreement product is at most $\sqrt{N/K}$, for $n$ distinct primes $p_i$, $K$ the product of the
$k$ smallest of them for an integer $1\le k<n$, $m<K$ and received entries in $\mathbb{Z}_{p_i}$);
the exercise does not state the pair $(mB,B)$, other moduli or other $K$. -/
theorem badProduct_witness {K m : ℕ} (hp : ∀ i, 0 < p i) (h : Pairwise (Nat.Coprime on p))
    (hm : m < K) (hb : K * badProduct p a m ^ 2 ≤ ∏ i, p i) :
    Admissible (∏ i, p i) K (pack p a h) (m * badProduct p a m) (badProduct p a m) := by
  let B := badProduct p a m
  have hB : 0 < B := prod_pos fun i _ ↦ hp i
  refine ⟨?_, hB, hb, ?_⟩
  · calc (m * B) ^ 2 = m ^ 2 * B ^ 2 := mul_pow ..
         _ < K ^ 2 * B ^ 2 := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hm (by decide))
           (pow_pos hB _)
         _ ≤ _ := by nlinarith only [Nat.mul_le_mul_right K hb]
  · have hi (i : Fin n) : m * B ≡ pack p a h * B [MOD p i] := by
      by_cases good : m ≡ a i [MOD p i]
      · exact (good.trans ((pack_spec p a hp h).2 i).symm).mul_right _
      · have hd : p i ∣ B := dvd_prod_of_mem p (mem_filter.mpr ⟨mem_univ _, good⟩)
        exact (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_left_of_dvd hd m)).trans
          (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_left_of_dvd hd _)).symm
    simpa [List.map_ofFn, List.prod_ofFn] using
      (Nat.modEq_list_map_prod_iff (moduli_pairwise p h)).mpr (fun i _ ↦ hi i)

private theorem scaled_bounds {N K m B y z : ℕ} (hm : m < K) (hB : 0 < B)
    (hb : K * B ^ 2 ≤ N) (hy : y ^ 2 < N * K) (hz : 0 < z) (hKz : K * z ^ 2 ≤ N) :
    B * y < N ∧ B * (m * z) < N := by
  constructor
  · apply (Nat.pow_lt_pow_iff_left (n := 2) (by decide)).mp
    calc (B * y) ^ 2 = B ^ 2 * y ^ 2 := mul_pow ..
         _ < B ^ 2 * (N * K) := Nat.mul_lt_mul_of_pos_left hy (pow_pos hB _)
         _ ≤ N ^ 2 := by nlinarith only [Nat.mul_le_mul_left N hb]
  · have hzB : K * B * z ≤ N := by
      apply (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp
      calc (K * B * z) ^ 2 = (K * B ^ 2) * (K * z ^ 2) := by ring
           _ ≤ N ^ 2 := by simpa [sq] using Nat.mul_le_mul hb hKz
    calc B * (m * z) < B * (K * z) := Nat.mul_lt_mul_of_pos_left
           (Nat.mul_lt_mul_of_pos_right hm hz) hB
         _ = K * B * z := by ring
         _ ≤ N := hzB

/-- **Certificate for every congruence solution.** Let $p_1,\dots,p_n$ be positive, pairwise
coprime natural numbers (the moduli) with product $N$ (the family may be empty, with $N=1$), let
$a_1,\dots,a_n$ be natural numbers (the received entries), and let $r$ be the Chinese-remainder
representative of the $a_i$: the natural number $r<N$ with $r\equiv a_i\pmod{p_i}$ for every $i$.
Let $K$ and $m$ be natural numbers with $m<K$ and $KB^2\le N$, where $B$ is the product of the
$p_i$ over those $i$ with $m\not\equiv a_i\pmod{p_i}$ (the empty product is $1$). Then for all
natural numbers $y$ and $z$ with $y^2<NK$, $z>0$, $Kz^2\le N$ and $y\equiv rz\pmod N$, the
integer $B(y-mz)$ is a multiple of $N$ with absolute value strictly below $N$, and $y=mz$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.11(2b), (12.19), pp. 267–268, asks to prove
$m=y/z$ for every admissible pair, for increasing prime moduli, reduced residues, $K$ the
product of the $k$ smallest primes, and a message $m<K$ with $B\le\sqrt{N/K}$. The certificate
$N\mid B(y-mz)$ with $|B(y-mz)|<N$ and its extension to positive pairwise coprime moduli,
arbitrary $K$ and unreduced natural entries are proved here. -/
theorem solution_certificate {K m y z : ℕ} (hp : ∀ i, 0 < p i) (h : Pairwise (Nat.Coprime on p))
    (hm : m < K) (hb : K * badProduct p a m ^ 2 ≤ ∏ i, p i)
    (hs : Admissible (∏ i, p i) K (pack p a h) y z) :
    let N := ∏ i, p i
    let B := badProduct p a m
    (N : ℤ) ∣ (B : ℤ) * (y - (m : ℤ) * z) ∧ |(B : ℤ) * (y - (m : ℤ) * z)| < N ∧ y = m * z := by
  let B := badProduct p a m
  let N := ∏ i, p i
  have hw := badProduct_witness p a hp h hm hb
  have hB : 0 < B := hw.2.1
  have H : B * (m * z) ≡ B * y [MOD N] := by
    have H₁ := hw.2.2.2.mul_right z
    have H₂ := hs.2.2.2.mul_left B
    exact (by simpa [B, mul_assoc, mul_comm, mul_left_comm] using H₁ :
      B * (m * z) ≡ B * (pack p a h * z) [MOD N]).trans H₂.symm
  obtain ⟨hy', hz'⟩ := scaled_bounds hm hB hb hs.1 hs.2.1 hs.2.2.1
  have hd : (N : ℤ) ∣ (B : ℤ) * (y - (m : ℤ) * z) := by
    simpa [Int.natCast_mul, mul_sub] using H.dvd
  have habs : |(B : ℤ) * (y - (m : ℤ) * z)| < N := by
    rw [abs_lt, mul_sub]
    have ha : (B : ℤ) * y < N := by exact_mod_cast hy'
    have hc : (B : ℤ) * ((m : ℤ) * z) < N := by exact_mod_cast hz'
    have h₁ : 0 ≤ (B : ℤ) * y := by positivity
    have h₂ : 0 ≤ (B : ℤ) * ((m : ℤ) * z) := by positivity
    constructor <;> omega
  exact ⟨hd, habs, (Nat.eq_of_mul_eq_mul_left hB (H.eq_of_lt_of_lt hz' hy')).symm⟩

private def search (N K r : ℕ) : Option (ℕ × ℕ) :=
  ((List.range (N * K)).flatMap fun y ↦ (List.range (N + 1)).map (y, ·)).find?
    fun v ↦ decide (Admissible N K r v.1 v.2)

/-- **Finite validated quotient decoder.**
For a finite (possibly empty) sequence of pairwise coprime natural moduli $p_i$, received natural
values $a_i$ and a natural cutoff $K$, write $N=\prod_i p_i$ and let $r$ be the Chinese-remainder
representative of the $a_i$, a natural number with $r\equiv a_i\pmod{p_i}$ for every $i$. Search
pairs $(y,z)$ of naturals with $y^2<NK$, $z>0$, $Kz^2\le N$ and $y\equiv rz\pmod N$. If a pair is
found (the first one: least $y$, then least $z$), return $m=\lfloor y/z\rfloor$ only if $m<K$ and
$KB^2\le N$, where $B$ is the product of the $p_i$ over those $i$ with $m\not\equiv a_i\pmod{p_i}$.
Otherwise report failure.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.11(2), pp. 267–268 (the packing, the bounded pair and
the recovery $m=y/z$ when some $m<K$ satisfies condition (12.19), for $n$ distinct primes $p_i$,
$K$ the product of the $k$ smallest of them for an integer $1\le k<n$ and received entries in
$\mathbb{Z}_{p_i}$); the exercise does not state a finite search over pairs, the validation step,
other moduli, other $K$ or unreduced entries. -/
def decode (K : ℕ) (h : Pairwise (Nat.Coprime on p)) : Option ℕ :=
  let N := ∏ i, p i
  (search N K (pack p a h)).bind fun v ↦
    let m := v.1 / v.2
    if m < K ∧ K * badProduct p a m ^ 2 ≤ N then some m else none

/-- **Exact success criterion.** Let $p_1,\dots,p_n$ be positive, pairwise coprime natural numbers
(the moduli; $n=0$ allowed) and $a_1,\dots,a_n$ any natural numbers (the received representatives),
let $N=p_1\cdots p_n$, and for a natural number $x$ let $B(x)$ be the product of the $p_i$ with
$x\not\equiv a_i\pmod{p_i}$. For all natural numbers $K$ and $m$, the decoder `decode` run with
bound $K$ returns $m$ if and only if $m<K$ and $K\,B(m)^2\le N$ (equality allowed).

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.11(2), pp. 267–268 (condition (12.19) and the
recovery of $m$ in parts 2(a)–(b), for $n$ distinct primes $p_i$, $K$ the product of the $k$
smallest of them for an integer $1\le k<n$, $m<K$ and received entries in $\mathbb{Z}_{p_i}$); the
exercise does not state this decoder or a characterisation of its output. -/
theorem decode_eq_some_iff {K m : ℕ} (hp : ∀ i, 0 < p i) (h : Pairwise (Nat.Coprime on p)) :
    decode p a K h = some m ↔ m < K ∧ K * badProduct p a m ^ 2 ≤ ∏ i, p i := by
  let N := ∏ i, p i
  let r := pack p a h
  let B := badProduct p a m
  constructor
  · intro hx
    rw [decode, Option.bind_eq_some_iff] at hx
    obtain ⟨v, _, hv⟩ := hx
    dsimp only at hv
    split_ifs at hv with ok; simp_all
  · rintro ⟨hm, hb⟩
    have hw := badProduct_witness p a hp h hm hb
    have hK : 0 < K := by omega
    have hpair : (search N K r).isSome := by
      apply List.find?_isSome.mpr
      refine ⟨(m * B, B), List.mem_flatMap.mpr ⟨m * B, List.mem_range.mpr ?_, ?_⟩,
        by simpa using hw⟩
      · exact (Nat.le_self_pow (n := 2) (by decide) _).trans_lt hw.1
      · apply List.mem_map.mpr
        refine ⟨B, List.mem_range.mpr ?_, rfl⟩
        have hB₂ := Nat.le_self_pow (n := 2) (by decide) B
        have h₁ := Nat.mul_le_mul_right (B ^ 2) hK
        change K * B ^ 2 ≤ N at hb
        omega
    obtain ⟨⟨y,z⟩, hfind⟩ := Option.isSome_iff_exists.mp hpair
    have hs : Admissible N K r y z := by
      exact of_decide_eq_true
        (List.find?_some (p := fun v : ℕ × ℕ ↦ decide (Admissible N K r v.1 v.2)) hfind)
    have he := (solution_certificate p a hp h hm hb hs).2.2
    change (search N K r).bind _ = _
    rw [hfind, Option.bind_some]
    simp [he, Nat.mul_div_cancel _ hs.2.1, hm, hb]

end MathlibExt.Combinatorics.Coding.ResidueQuotientDecoder
