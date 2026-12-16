/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon
public import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Order.Interval.Finset.Nat

/-!
# Reed–Solomon correction after binary serialization

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.16(2), p. 107. The exercise asks for a
large-length rate-versus-burst guarantee and suggests Reed–Solomon codes. Here serialization
and a finite count of affected symbol blocks give sufficient uniqueness and decoder conditions;
the asymptotic code-family construction is not asserted.
-/

public section

namespace Cslib.CodingTheory.ReedSolomon

open Finset Polynomial LinearCode

/-- **Binary symbol labeling.** Enumerate the letters and use the low $m$ bits of the index,
least significant bit first. An alphabet with at most $2^m$ letters fits without collisions.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.16(2), p. 107, for the binary burst-correction
problem. This finite formulation and its conventions are used here, rather than asserted in
the exercise. -/
noncomputable def binaryLabel (F : Type*) [Fintype F] (m : ℕ) (hq : Fintype.card F ≤ 2 ^ m) :
    F ↪ (Fin m → Bool) where
  toFun x i := ((Fintype.equivFin F x).val).testBit i.val
  inj' := by
    intro x y h
    apply (Fintype.equivFin F).injective
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < m
    · exact congrFun h ⟨i,hi⟩
    · have hcap := hq.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi))
      rw [Nat.testBit_lt_two_pow ((Fintype.equivFin F x).isLt.trans_le hcap),
        Nat.testBit_lt_two_pow ((Fintype.equivFin F y).isLt.trans_le hcap)]

/-- **Serialized word.** Lay out the $m$-bit labels of consecutive symbols next to one another.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.16(2), p. 107, for the binary burst-correction
problem. This finite formulation and its conventions are used here, rather than asserted in
the exercise. -/
@[expose] def serializeBits {F : Type*} {n m : ℕ} (b : F ↪ (Fin m → Bool)) (c : Fin n → F)
    (i : Fin (n * m)) : Bool := b (c (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

/-- **Burst coverage.** Every disagreement has a position in one of the $s$ half-open windows
$[a,a+t)$. Windows may overlap or be empty after intersection with the word; there is no wraparound.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.16(2), p. 107, for the binary burst-correction
problem. This finite formulation and its conventions are used here, rather than asserted in
the exercise. -/
@[expose] def BurstCovered {N : ℕ} (s t : ℕ) (x y : Fin N → Bool) : Prop :=
  ∃ a : Fin s → ℕ, ∀ i, x i ≠ y i → ∃ j, a j ≤ i.val ∧ i.val < a j + t

/-- **Blocks touched by a window.** Block $j$ is counted if some bit at offset $mj+k$,
$0\le k<m$, is in the window starting at $a$ of length $t$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.16(2), p. 107, for the binary burst-correction
problem. This finite formulation and its conventions are used here, rather than asserted in
the exercise. -/
@[expose] def touchedBlocks (n m a t : ℕ) : Finset (Fin n) :=
  univ.filter fun j ↦ ∃ k : Fin m, a ≤ k.val + m*j.val ∧ k.val + m*j.val < a+t

/-- **Cost of a single bit burst.** For symbol blocks of positive length $m$, a window $[a,a+t)$ of
exactly $t$ consecutive bits meets at most $1+\lceil\max\{t-1,0\}/m\rceil$ blocks.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.16(2), p. 107, for the binary burst-correction
problem. This finite formulation and its conventions are used here, rather than asserted in
the exercise. -/
theorem card_touchedBlocks_le (n m a t : ℕ) (hm : 0 < m) :
    (touchedBlocks n m a t).card ≤ 1 + ((t - 1) ⌈/⌉ m) := by
  let u := (t-1) ⌈/⌉ m
  have hu : t-1 ≤ m*u := (ceilDiv_le_iff_le_mul hm).mp le_rfl
  calc _ ≤ (Icc (a/m) (a/m+u)).card := by
         apply card_le_card_of_injOn Fin.val _ (fun _ _ _ _ he ↦ Fin.ext he)
         intro j hj
         obtain ⟨k,hlo,hhi⟩ := (mem_filter.mp hj).2
         have hd : (k.val + m * j.val) / m = j.val := by
           rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt k.isLt, Nat.zero_add]
         apply mem_Icc.mpr
         constructor
         · exact hd ▸ Nat.div_le_div_right (c := m) hlo
         · have h : k.val + m*j.val ≤ a + m*u := by omega
           simpa only [hd, Nat.add_mul_div_left _ _ hm] using Nat.div_le_div_right (c := m) h
       _ = _ := by rw [Nat.card_Icc]; dsimp [u]; omega

/-- **Reading noisy blocks.** Invert the symbol labeling on its image and choose an arbitrary
symbol otherwise. An intact block always reads back to its transmitted symbol.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.16(2), p. 107, for the binary burst-correction
problem. This finite formulation and its conventions are used here, rather than asserted in
the exercise. -/
@[expose] noncomputable def readBlocks {F : Type*} [Nonempty F] {n m : ℕ} (b : F ↪ (Fin m → Bool))
    (y : Fin (n * m) → Bool) (j : Fin n) : F :=
  Function.invFun b (fun k ↦ y (finProdFinEquiv (j, k)))

/-- **From burst errors to symbol errors.** Suppose each symbol of a nonempty alphabet has a
distinct label of $m>0$ bits. Read back the $n$ consecutive labels of a transmitted word after
errors confined to $s$ windows of length $t$. At most $s(1+\lceil\max\{t-1,0\}/m\rceil)$
symbols differ from those transmitted, even when an unrecognized label is read as an arbitrary
symbol.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.16(2), p. 107, for the binary burst-correction
problem. This finite formulation and its conventions are used here, rather than asserted in
the exercise. -/
theorem hammingDist_readBlocks_le {F : Type*} [Nonempty F] [DecidableEq F] {n m s t : ℕ}
    (hm : 0 < m) (b : F ↪ (Fin m → Bool)) {c : Fin n → F} {y : Fin (n * m) → Bool}
    (h : BurstCovered s t (serializeBits b c) y) :
    hammingDist (readBlocks b y) c ≤ s * (1 + ((t - 1) ⌈/⌉ m)) := by
  obtain ⟨a,ha⟩ := h
  let U := univ.biUnion fun j : Fin s ↦ touchedBlocks n m (a j) t
  calc _ ≤ U.card := by
         apply card_le_card
         intro j hj
         have hn := (mem_filter.mp hj).2
         by_contra hnot
         apply hn
         have bits : (fun k : Fin m ↦ y (finProdFinEquiv (j,k))) = b (c j) := by
           funext k
           by_contra he
           have bad : serializeBits b c (finProdFinEquiv (j,k)) ≠ y (finProdFinEquiv (j,k)) := by
             simpa only [serializeBits, Equiv.symm_apply_apply] using Ne.symm he
           obtain ⟨l,hl⟩ := ha _ bad
           exact hnot (mem_biUnion.mpr ⟨l,mem_univ _,mem_filter.mpr ⟨mem_univ _,k,hl⟩⟩)
         exact (congrArg (Function.invFun b) bits).trans (Function.leftInverse_invFun b.injective _)
       _ ≤ ∑ j : Fin s, (touchedBlocks n m (a j) t).card := card_biUnion_le
       _ ≤ ∑ _j : Fin s, (1 + ((t - 1) ⌈/⌉ m)) :=
         sum_le_sum fun j _ ↦ card_touchedBlocks_le n m (a j) t hm
       _ = _ := by simp

/-- **Burst correction by Reed–Solomon decoding.** Over a field $F$ with distinct evaluation points
$\alpha_1,\dots,\alpha_n$, let $p$ have degree below $k\le n$. Encode its evaluations using
distinct $m$-bit labels, where $m>0$. Suppose the received string differs from that encoding
only within $s$ windows of length $t$. Set $B=s(1+\lceil\max\{t-1,0\}/m\rceil)$. If $2B<n-k+1$,
reading the symbol blocks and applying the Berlekamp–Welch decoder with any valid key-equation
solver of budget $B$ returns $p$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.16(2), p. 107 (finite precursor; no asymptotic
rate claim). -/
theorem decode_readBlocks_of_bursts {F : Type*} [Field F] [DecidableEq F] {n m s t k : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (hkn : k ≤ n) (hm : 0 < m)
    (b : F ↪ (Fin m → Bool)) (hd : 2 * (s * (1 + ((t - 1) ⌈/⌉ m))) < n - k + 1)
    (S : KeySolver α k (s * (1 + ((t - 1) ⌈/⌉ m)))) {p : F[X]} (hp : p.degree < k)
    {y : Fin (n * m) → Bool} (h : BurstCovered s t (serializeBits b (encode α p)) y) :
    decode S (readBlocks b y) = some p :=
  (decode_eq_some_iff hα (by omega) S).mpr ⟨hp, hammingDist_readBlocks_le hm b h⟩

/-- **Unique correction for the serialized code.** Over a field $F$ with distinct evaluation points
$\alpha_1,\dots,\alpha_n$, represent symbols by distinct labels of $m>0$ bits. Suppose two
evaluation words of polynomials of degree below $k$ are each consistent with the same received
string up to $s$ windows of length $t$. Then the words coincide whenever $2B<\max\{n-k,0\}+1$
with $B=s(1+\lceil\max\{t-1,0\}/m\rceil)$. Their windows need not be the same.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.16(2), p. 107, for the binary burst-correction
problem. This finite formulation and its conventions are used here, rather than asserted in
the exercise. -/
theorem eq_of_burstCovered {F : Type*} [Field F] {n m s t k : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (hm : 0 < m) (b : F ↪ (Fin m → Bool))
    (hd : 2 * (s * (1 + ((t - 1) ⌈/⌉ m))) < n - k + 1) {c d : Fin n → F} (hc : c ∈ code α k)
    (hd' : d ∈ code α k) {y : Fin (n * m) → Bool} (h₁ : BurstCovered s t (serializeBits b c) y)
    (h₂ : BurstCovered s t (serializeBits b d) y) : c = d := by
  classical
  by_contra hne
  have hmin := (le_minDist_code (k := k) hα).trans (LinearCode.minDist_le hc hd' hne)
  have hh : n - k + 1 ≤ hammingDist c d := by exact_mod_cast hmin
  have hdist := hammingDist_triangle c (readBlocks b y) d
  rw [hammingDist_comm c (readBlocks b y)] at hdist
  have hleft := hammingDist_readBlocks_le hm b h₁
  have hright := hammingDist_readBlocks_le hm b h₂
  omega

/-- **Finite burst budget at a prescribed rate.** Let $n,m>0$, $k\le n$ and $\varepsilon\ge0$.
Suppose the nominal covered fraction $st/(nm)$ is at most $(1-k/n-\varepsilon)/2$ and
$2m\le\varepsilon t$. Then $2s(1+\lceil\max\{t-1,0\}/m\rceil)<n-k+1$: even counting the extra
blocks at window boundaries, twice the symbol-error budget stays below the Reed–Solomon
distance $n-k+1$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.16(2), p. 107, for the binary burst-correction
problem. This finite formulation and its conventions are used here, rather than asserted in
the exercise. -/
theorem burstBudget_lt_of_fraction {n k m s t : ℕ} (hn : 0 < n) (hm : 0 < m) (hk : k ≤ n)
    {ε : ℝ} (hε : 0 ≤ ε) (hlong : 2 * (m : ℝ) ≤ ε * t)
    (hfrac : (s : ℝ) * t / (n * (m : ℝ)) ≤ (1 - (k : ℝ) / n - ε) / 2) :
    2 * (s * (1 + ((t - 1) ⌈/⌉ m))) < n - k + 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have h := (div_le_iff₀ (mul_pos hn' hm')).mp hfrac
  have hid : (1 - (k : ℝ)/n - ε)/2 * (n * (m : ℝ)) =
      (((n : ℝ) - k)*m - ε*(n * m))/2 := by field_simp
  rw [hid] at h
  have htot : 2 * (s : ℝ) * t ≤ n * (m : ℝ) := by
    nlinarith only [h, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hm'.le,
      mul_nonneg hε (mul_nonneg hn'.le hm'.le)]
  have hextra : 2 * (s : ℝ) * (2 * m) ≤ ε * (n * m) := calc
    _ ≤ 2 * (s : ℝ) * (ε * t) := mul_le_mul_of_nonneg_left hlong (by positivity)
    _ = ε * (2 * (s : ℝ) * t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htot hε
  have hreal : 2 * (s : ℝ) * (t + 2 * m) ≤ ((n-k : ℕ) : ℝ) * m := by
    rw [Nat.cast_sub hk]; linarith only [h, hextra]
  have hnat : 2*s*(t+2*m) ≤ (n-k)*m := by exact_mod_cast hreal
  have hfloor : m * ((t - 1) ⌈/⌉ m) ≤ t-1+m-1 := by
    rw [Nat.ceilDiv_eq_add_pred_div, mul_comm]; exact Nat.div_mul_le_self _ _
  have hround : m * (1 + ((t - 1) ⌈/⌉ m)) ≤ t+2*m := by rw [mul_add, mul_one]; omega
  have hmul : (2 * (s * (1 + ((t - 1) ⌈/⌉ m)))) * m ≤ (n-k)*m := calc
    _ = (2*s) * (m * (1 + ((t - 1) ⌈/⌉ m))) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left (2*s) hround).trans hnat
  exact Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_right hmul hm)

/-- **Unique correction at the finite rate/radius bound.** Over a field $F$ with distinct
evaluation points $\alpha_1,\dots,\alpha_n$, take $n>0$, $k\le n$, and distinct symbol labels
of $m>0$ bits. If $\varepsilon\ge0$, $2m\le\varepsilon t$ and
$st/(nm)\le(1-k/n-\varepsilon)/2$, at most one evaluation word of degree below $k$ can differ
from a given received string within $s$ windows of length $t$. The ratio $k/n$ uses field
symbols as its units.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.16(2), p. 107, for the binary burst-correction
problem. This finite formulation and its conventions are used here, rather than asserted in
the exercise. -/
theorem eq_of_burstCovered_of_fraction {F : Type*} [Field F] {n m s t k : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (hn : 0 < n) (hm : 0 < m) (hk : k ≤ n)
    (b : F ↪ (Fin m → Bool)) {ε : ℝ} (hε : 0 ≤ ε) (hlong : 2 * (m : ℝ) ≤ ε * t)
    (hfrac : (s : ℝ) * t / (n * (m : ℝ)) ≤ (1 - (k : ℝ) / n - ε) / 2)
    {c d : Fin n → F} (hc : c ∈ code α k) (hd : d ∈ code α k) {y : Fin (n * m) → Bool}
    (h₁ : BurstCovered s t (serializeBits b c) y) (h₂ : BurstCovered s t (serializeBits b d) y) :
    c = d :=
  eq_of_burstCovered hα hm b (burstBudget_lt_of_fraction hn hm hk hε hlong hfrac) hc hd h₁ h₂

end Cslib.CodingTheory.ReedSolomon
