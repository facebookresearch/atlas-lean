/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.RandomCodingBound
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Reversing high crossover noise in a symmetric channel

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercises 6.1–6.2, pp. 128–129, ask to transfer reliable
decoding to higher crossover, preserving polynomial-time decoding (randomization is allowed in
6.2). Here a uniform different-letter postprocessor is analyzed by exact single-use, block and
messagewise probability identities; neither capacity nor running time is proved.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace MathlibExt.InformationTheory.ReverseSymmetricNoise

open Finset RandomCodingBound
open scoped ENNReal

variable {A : Type*} [Fintype A] [DecidableEq A]

private abbrev Prob := Set.Icc (0 : ℝ) 1
private lemma denom_pos {q : ℕ} (hq : 2 ≤ q) : 0 < (q : ℝ) - 1 :=
  sub_pos.mpr (by exact_mod_cast (show 1 < q by omega))

private noncomputable def mass (p : Prob) (x y : A) : ℝ :=
  if y = x then 1 - p.val else p.val / (Fintype.card A - 1 : ℝ)

private lemma mass_nonneg (hq : 2 ≤ Fintype.card A) (p : Prob) (x y : A) : 0 ≤ mass p x y := by
  unfold mass
  split <;> first | exact sub_nonneg.mpr p.prop.2 | exact div_nonneg p.prop.1 (denom_pos hq).le

private lemma mass_sum (hq : 2 ≤ Fintype.card A) (p : Prob) (x : A) : ∑ y, mass p x y = 1 := by
  rw [← sum_erase_add univ _ (mem_univ x)]
  have he (y : A) (hy : y ∈ univ.erase x) : mass p x y = p.val / (Fintype.card A - 1 : ℝ) :=
    ite_eq_right (mem_erase.mp hy).1
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ x), card_univ,
    Nat.cast_sub (by omega : 1 ≤ Fintype.card A), Nat.cast_one]
  simp only [mass, ↓reduceIte]
  field_simp [(denom_pos hq).ne']; ring

/-- **Symmetric channel on a finite alphabet.**
For $q\ge2$ symbols and crossover probability $0\le p\le1$, the row for input $x$ is a PMF:
output $x$ has mass $1-p$, and every other output has mass $p/(q-1)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.2, p. 117, defines the binary channel and gives the $q$-ary
transition matrix in the range $0\le p\le1-1/q$, referring to §6.5, Exercises 6.1–6.2, pp.
128–129, for high noise. Here its rows are defined as probability mass functions on any finite
$q$-letter alphabet for all $0\le p\le1$. -/
noncomputable def qsc (hq : 2 ≤ Fintype.card A) (p : Set.Icc (0 : ℝ) 1) (x : A) : PMF A :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal (mass p x y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ mass_nonneg hq p x y), mass_sum hq,
      ENNReal.ofReal_one])

/-- **Single-symbol transition probabilities.**
Consider the $q$-ary symmetric channel on an alphabet of $q\ge2$ letters with decidable equality and
total crossover probability $p\in[0,1]$. Given input $x$, the probability of a specified output $y$
is $1-p$ when $x=y$, and $p/(q-1)$ otherwise.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.2, p. 117, gives diagonal mass $1-p$ and off-diagonal mass
$p/(q-1)$ for $0\le p\le1-1/q$ in the $q$-ary model; see also §6.5, Exercises 6.1–6.2, pp.
128–129. The atom formula for the formal probability law over the whole range $p\in[0,1]$ is
verified here. -/
theorem qsc_apply (hq : 2 ≤ Fintype.card A) (p : Set.Icc (0 : ℝ) 1) (x y : A) :
    (qsc hq p x y).toReal = if y = x then 1 - p.val else p.val / (Fintype.card A - 1 : ℝ) :=
  ENNReal.toReal_ofReal (mass_nonneg hq p x y)

/-- **Uniform different-letter postprocessor.**
For a received symbol $y$ in an alphabet of size $q\ge2$, draw one of the other $q-1$ symbols
uniformly. This is the symmetric channel at crossover one.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercises 6.1–6.2, pp. 128–129, ask for a high-noise decoder
reduction, allowing randomization in the nonbinary case. Uniform replacement by a different
letter is the postprocessor chosen here, not a step specified by the exercises. -/
@[expose] noncomputable def replace (hq : 2 ≤ Fintype.card A) (y : A) : PMF A :=
  qsc hq ⟨1, by constructor <;> norm_num⟩ y

/-- **Crossover after replacement.**
For the $q$-ary symmetric channel with $q\ge2$ and $p\in[0,1]$, replacing the received letter
uniformly by a different letter gives total crossover probability $1-p/(q-1)\in[0,1]$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercises 6.1–6.2, pp. 128–129, ask for decoder transfer but
do not prescribe the effective crossover. For the replacement used here the value $1-p/(q-1)$
lies in $[0,1]$ for every $p\in[0,1]$. -/
@[expose] noncomputable def reverseParam {q : ℕ} (hq : 2 ≤ q) (p : Set.Icc (0 : ℝ) 1) :
    Set.Icc (0 : ℝ) 1 :=
  ⟨1 - p.val / (q - 1 : ℝ), by
    have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
    constructor
    · exact sub_nonneg.mpr ((div_le_one (denom_pos hq)).mpr (by linarith [p.prop.2]))
    · exact sub_le_self _ (div_nonneg p.prop.1 (denom_pos hq).le)⟩

omit [DecidableEq A] in
private lemma bind_real {B : Type*} (P : PMF A) (W : A → PMF B) (z : B) :
    ((P.bind W) z).toReal = ∑ y, (P y).toReal * (W y z).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun y _ ↦
    ENNReal.mul_ne_top (P.apply_ne_top _) ((W y).apply_ne_top _))]
  simp only [ENNReal.toReal_mul]

/-- **Exact composition with different-letter replacement.**
Send $x$ through the $q$-ary symmetric channel with $q\ge2$ and crossover $p\in[0,1]$, then replace
its output uniformly by a different letter. The resulting row is exactly the symmetric channel row
at crossover $1-p/(q-1)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercises 6.1–6.2, pp. 128–129, ask for existence of a
high-noise reduction. The exact channel identity after one independent different-letter
replacement, with crossover $1-p/(q-1)$ for all $p\in[0,1]$, is proved here. -/
theorem bind_replace (hq : 2 ≤ Fintype.card A) (p : Set.Icc (0 : ℝ) 1) (x : A) :
    (qsc hq p x).bind (replace hq) = qsc hq (reverseParam hq p) x := by
  apply PMF.ext
  intro z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [bind_real]
  let D := (Fintype.card A : ℝ) - 1
  have he y (hy : y ∈ univ.erase z) :
      (qsc hq p x y).toReal * ((replace hq y) z).toReal = mass p x y * (1 / D) := by
    congr 1
    · exact qsc_apply ..
    · simp [replace, qsc_apply, (mem_erase.mp hy).1.symm, D]
  have hs := sum_erase_add univ (mass p x) (mem_univ z)
  rw [mass_sum hq] at hs
  have hz : (replace hq z z).toReal = 0 := by simp [replace, qsc_apply]
  rw [← sum_erase_add univ (fun y ↦ (qsc hq p x y).toReal * (replace hq y z).toReal) (mem_univ z),
    hz, mul_zero, add_zero, sum_congr rfl he, ← sum_mul, eq_sub_of_add_eq hs, qsc_apply]
  by_cases h : z = x <;> simp [mass, reverseParam, h, D] <;> ring

/-- **High crossover becomes low crossover.**
For integer $q\ge2$ and $p\in[0,1]$ strictly above $(q-1)/q$, uniform different-letter
postprocessing gives a crossover strictly below $(q-1)/q$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.2, p. 129, assumes decoding through $1-1/q$ and
prints the target range $p\prime>1-1/2$. Here the strict arithmetic claim is that replacement
sends $p>1-1/q$ below $1-1/q$; the intermediate range already belongs to the exercise’s
premise.
-/
theorem reverseParam_lt {q : ℕ} (hq : 2 ≤ q) (p : Set.Icc (0 : ℝ) 1)
    (hp : (q - 1 : ℝ) / q < p.val) : (reverseParam hq p).val < (q - 1 : ℝ) / q := by
  have h := div_lt_div_of_pos_right hp (denom_pos hq)
  have hq₀ : (q : ℝ) ≠ 0 := by positivity
  have he : 1 - ((q - 1 : ℝ) / q) / (q - 1 : ℝ) = (q - 1 : ℝ) / q := by
    field_simp [(denom_pos hq).ne']
  exact (sub_lt_sub_left h 1).trans_eq he

/-- **Uniform output at the crossover threshold.**
For the $q$-ary symmetric channel with $q\ge2$ and crossover $p=(q-1)/q$, each output symbol has
probability $1/q$ for every input symbol.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.2, p. 117, gives the symmetric transition matrix, and §6.5,
Exercise 6.2, p. 129, uses $1-1/q$ as its low-noise cutoff. The input-independent atom mass
$1/q$ at equality is derived here, not a separate conclusion requested by the exercise. -/
theorem uniform_at_threshold (hq : 2 ≤ Fintype.card A) (p : Set.Icc (0 : ℝ) 1)
    (hp : p.val = (Fintype.card A - 1 : ℝ) / Fintype.card A) (x y : A) :
    (qsc hq p x y).toReal = 1 / Fintype.card A := by
  have hq₀ : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card A ≠ 0)
  rw [qsc_apply, hp]
  split <;> field_simp [(denom_pos hq).ne']; ring

/-- **Memoryless block output law after replacement.**
For any length $n$, finite alphabet of size $q\ge2$, input word $x$, output word $z$, and
crossover $p\in[0,1]$, pass $x$ through independent symmetric channels and independently replace
each received symbol by a uniformly chosen different symbol. Summing over all intermediate words
gives exactly the transition probability from $x$ to $z$ at crossover $1-p/(q-1)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.2, pp. 116–117, assumes independent symbol noise; §6.5,
Exercises 6.1–6.2, pp. 128–129, ask for decoder transfer. The exact block-law identity under
independent different-letter replacements is proved here for every length and crossover. -/
theorem block_replace (hq : 2 ≤ Fintype.card A) (p : Set.Icc (0 : ℝ) 1) {n : ℕ}
    (x z : Fin n → A) :
    ∑ y : Fin n → A, blockTransition (qsc hq p) x y * blockTransition (replace hq) y z =
      blockTransition (qsc hq (reverseParam hq p)) x z := by
  unfold blockTransition
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y ↦ (qsc hq p (x i) y).toReal * (replace hq y (z i)).toReal)]
  apply prod_congr rfl
  intro i _
  rw [← bind_real, bind_replace]

/-- **Messagewise decoding success is preserved.**
Fix any length-$n$ encoder and deterministic decoder on a finite alphabet with $q\ge2$ symbols, a
crossover probability $p\in[0,1]$, and one transmitted message $m$. Using the memoryless $q$-ary
symmetric channel at crossover $p$ and independently replacing each received letter uniformly by a
different letter gives the same success probability for $m$ as using the same encoder and decoder on
the memoryless $q$-ary symmetric channel at crossover $1-p/(q-1)$. No message prior is needed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercises 6.1–6.2, pp. 128–129, ask for successful
transmission and polynomial-time decoder transfer. Here the block-law identity gives equal
success probabilities for each fixed message and deterministic decoder, without a prior or a
running-time bound. -/
theorem success_replace (hq : 2 ≤ Fintype.card A) (p : Set.Icc (0 : ℝ) 1) {n : ℕ}
    {M : Type*} [DecidableEq M] (enc : M → Fin n → A) (dec : (Fin n → A) → M) (m : M) :
    ∑ y, blockTransition (qsc hq p) (enc m) y *
        ∑ z ∈ univ.filter (fun z ↦ dec z = m), blockTransition (replace hq) y z =
      ∑ z ∈ univ.filter (fun z ↦ dec z = m),
        blockTransition (qsc hq (reverseParam hq p)) (enc m) z := by
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ ↦ block_replace hq p (enc m) z

end MathlibExt.InformationTheory.ReverseSymmetricNoise
