/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import MathlibExt.InformationTheory.HammingBallVolume
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-!
# Lists for arbitrary erasures in a random fixed-size code

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.14(2),(4), pp. 155–156, asks for an achievable
erasure-list rate and exponential converse. The exact-size ensemble, finite binomial estimate
and per-visible-set converse are worked out here.
-/

public section

namespace MathlibExt.Combinatorics.Coding.RandomErasureLists

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}

/-- **Erasure list for a partial word.** From a finite code $C$ of length $n$ over an alphabet
with decidable equality, retain exactly the codewords whose restriction to the visible positions
$T$ equals the given assignment $y:T\to A$. No symbol is prescribed outside $T$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.14, pp. 155–156 (candidate list). -/
def fiber (C : Finset (Fin n → A)) (T : Finset (Fin n)) (y : T → A) :=
  C.filter fun x ↦ (fun j : T ↦ x j) = y

/-- **Bad fixed-size codes for arbitrary erasures.** Among all subsets of size $M$ of the
length-$n$ word space over a finite alphabet, select the codes for which some choice of exactly
$s$ visible coordinates and their symbols admits more than $L$ codewords. Sampling these subsets
uniformly means sampling distinct words without replacement.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.14(2), p. 155, asks for existence at a given rate
without prescribing a random ensemble. Here all subsets of a fixed size are sampled uniformly,
with distinct codewords. -/
def badCodes (A : Type*) [Fintype A] [DecidableEq A] (n M s L : ℕ) :=
  ((univ : Finset (Fin n → A)).powersetCard M).filter fun C ↦
    ∃ T : Finset (Fin n), T.card = s ∧ ∃ y : T → A, L < (fiber C T y).card

private theorem full_card (T : Finset (Fin n)) (y : T → A) :
    (fiber univ T y).card = Fintype.card A ^ (n - T.card) := by
  let box (i : Fin n) : Finset A := if h : i ∈ T then {y ⟨i, h⟩} else univ
  have hbox : fiber univ T y = Fintype.piFinset box := by
    ext x
    simp only [fiber, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ T
      · simpa [box, hi] using congrFun h ⟨i, hi⟩
      · simp [box, hi]
    · intro h
      funext j
      simpa [box, j.property] using h j
  have hc (i : Fin n) : (box i).card = if i ∈ T then 1 else Fintype.card A := by
    by_cases h : i ∈ T <;> simp [box, h]
  have hcomp : (univ.filter fun i ↦ i ∉ T) = Tᶜ := by ext; simp
  rw [hbox, Fintype.card_piFinset]
  simp [hc, prod_ite, hcomp, card_compl]

-- In a population partitioned into F equal classes of size B, the without-replacement
-- probability that r draws stay in one specified class is at most F^(-r).
private theorem choose_scale (B F r : ℕ) (hF : 0 < F) :
    B.choose r * F ^ r ≤ (B * F).choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    by_cases hr : r ≤ B
    · have hB : B ≤ B * F := Nat.le_mul_of_pos_right _ hF
      have hd : (B - r) * F ≤ B * F - r := by
        rw [Nat.sub_mul]; exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_right r hF) _
      apply Nat.le_of_mul_le_mul_right (c := r + 1) _ (Nat.succ_pos _)
      calc _ = (B.choose (r + 1) * (r + 1)) * F ^ r * F := by rw [pow_succ]; ring
           _ = (B.choose r * F ^ r) * ((B - r) * F) := by rw [Nat.choose_succ_right_eq]; ring
           _ ≤ _ := (Nat.mul_le_mul ih hd).trans_eq (Nat.choose_succ_right_eq (B * F) r).symm
    · simp [Nat.choose_eq_zero_of_lt (show B < r + 1 by omega)]

private theorem bad_count (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A]
    {n M s L : ℕ} (hs : s ≤ n) (hr : L + 1 ≤ M) :
    (badCodes A n M s L).card * Fintype.card A ^ (s * L) ≤
      n.choose s * M.choose (L + 1) * (Fintype.card A ^ n).choose M := by
  let q := Fintype.card A
  let N := q ^ n
  let B := q ^ (n - s)
  let F := q ^ s
  let r := L + 1
  let D := (N - r).choose (M - r)
  let allC := (univ : Finset (Fin n → A)).powersetCard M
  let sets := (univ : Finset (Fin n)).powersetCard s
  let candidates (T : Finset (Fin n)) (y : T → A) :=
    ((fiber univ T y).powersetCard r).biUnion fun W ↦ allC.filter (W ⊆ ·)
  have sub : badCodes A n M s L ⊆ sets.biUnion (fun T ↦ univ.biUnion (candidates T)) := by
    intro C hC
    obtain ⟨hM, T, hT, y, hlarge⟩ := mem_filter.mp hC
    obtain ⟨W, hW, hw⟩ := exists_subset_card_eq hlarge
    refine mem_biUnion.mpr ⟨T, mem_powersetCard.mpr ⟨subset_univ _, hT⟩,
      mem_biUnion.mpr ⟨y, mem_univ _, mem_biUnion.mpr ⟨W, mem_powersetCard.mpr ⟨?_, hw⟩,
        mem_filter.mpr ⟨hM, fun x hx ↦ (mem_filter.mp (hW hx)).1⟩⟩⟩⟩
    exact fun x hx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (hW hx)).2⟩
  have hcy (T : Finset (Fin n)) (hT : T ∈ sets) (y : T → A) :
      (candidates T y).card ≤ B.choose r * D := by
    apply card_biUnion_le.trans
    have step (W : Finset (Fin n → A)) (hw : W ∈ (fiber univ T y).powersetCard r) :
        (allC.filter (W ⊆ ·)).card = D := by
      have hc := (mem_powersetCard.mp hw).2
      rw [show (allC.filter (W ⊆ ·)).card = _ from card_filter_powersetCard_subset W univ M
        (subset_univ _) (hc ▸ hr), hc, card_univ, Fintype.card_pi_const]
    simp [sum_congr rfl step, full_card, (mem_powersetCard.mp hT).2, B, q]
  have ht (T : Finset (Fin n)) (hT : T ∈ sets) :
      (univ.biUnion (candidates T)).card ≤ F * (B.choose r * D) := by
    refine card_biUnion_le.trans ((sum_le_sum fun y _ ↦ hcy T hT y).trans_eq ?_)
    simp [F, q, (mem_powersetCard.mp hT).2]
  have bound : (badCodes A n M s L).card ≤ n.choose s * (F * (B.choose r * D)) := by
    refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum ht).trans_eq ?_))
    simp [sets]
  have hN : B * F = N := by simp [B, F, N, ← pow_add, Nat.sub_add_cancel hs]
  have hscale := (choose_scale B F r (pow_pos Fintype.card_pos _)).trans_eq
    (congrArg (·.choose r) hN)
  change _ ≤ n.choose s * M.choose r * N.choose M
  rw [pow_mul]
  calc _ ≤ (n.choose s * (F * (B.choose r * D))) * F ^ L := Nat.mul_le_mul_right _ bound
       _ = n.choose s * (B.choose r * F ^ r * D) := by dsimp [r]; rw [pow_succ]; ring
       _ ≤ n.choose s * (N.choose r * D) := by gcongr
       _ = _ := by
         rw [show N.choose r * D = N.choose M * M.choose r from (Nat.choose_mul hr).symm]; ring

/-- **Fixed-size random-code erasure bound.** Take a finite nonempty alphabet of size $q$,
length $n$, $s\le n$ visible coordinates, and $L<M\le q^n$. For a uniform $M$-element code the
probability that *any* choice of $s$ coordinates and visible symbols has more than $L$ candidates
is at most $\binom ns\binom M{L+1}/q^{sL}$. Unlike a table sampled with replacement, every
outcome has exactly $M$ distinct words.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.14(2), p. 155, asks for an achievable rate. The
finite failure-probability bound for uniform fixed-size codes is derived here, not stated by
the exercise. -/
theorem bad_fraction_le (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A]
    {n M s L : ℕ} (hs : s ≤ n) (hL : L < M) (hM : M ≤ Fintype.card A ^ n) :
    ((badCodes A n M s L).card : ℝ) / (Fintype.card A ^ n).choose M ≤
      (n.choose s * M.choose (L + 1) : ℕ) / (Fintype.card A : ℝ) ^ (s * L) := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hM)) (pow_pos (by positivity) _)]
  exact_mod_cast bad_count A hs hL

/-- **An erasure-list code of exact size.** For a finite nonempty alphabet of size $q$, let
$s\le n$ and $M\le q^n$. If $\binom ns\binom M{L+1}<q^{sL}$, some length-$n$ code of size
exactly $M$ admits at most $L$ candidates for every pattern of $s$ visible symbols. This
controls every erasure location simultaneously, with no algebraic structure required.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.14(2), p. 155, asks for a rate existence bound.
The strict binomial criterion producing exactly $M$ distinct words is established here.
-/
theorem exists_erasure_code (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A]
    {n M s L : ℕ} (hs : s ≤ n) (hM : M ≤ Fintype.card A ^ n)
    (h : n.choose s * M.choose (L + 1) < Fintype.card A ^ (s * L)) :
    ∃ C : Finset (Fin n → A), C.card = M ∧ ∀ T : Finset (Fin n), T.card = s →
      ∀ y : T → A, (fiber C T y).card ≤ L := by
  let allC := (univ : Finset (Fin n → A)).powersetCard M
  have hc : allC.card = (Fintype.card A ^ n).choose M := by simp [allC]
  by_cases hL : L < M
  · have hb := bad_count A hs hL
    have hpos := Nat.choose_pos hM
    have hlt : (badCodes A n M s L).card < allC.card := by
      rw [hc]
      apply Nat.lt_of_mul_lt_mul_right (a := Fintype.card A ^ (s * L))
      exact hb.trans_lt ((Nat.mul_lt_mul_of_pos_right h hpos).trans_eq (Nat.mul_comm ..))
    obtain ⟨C, hC, hgood⟩ := exists_mem_notMem_of_card_lt_card hlt
    refine ⟨C, (mem_powersetCard.mp hC).2, fun T hT y ↦ ?_⟩
    by_contra! hl
    exact hgood (mem_filter.mpr ⟨hC, T, hT, y, hl⟩)
  · obtain ⟨C, hC⟩ := card_pos.mp (hc ▸ Nat.choose_pos hM)
    refine ⟨C, (mem_powersetCard.mp hC).2, fun T _ y ↦ ?_⟩
    exact (card_filter_le ..).trans ((mem_powersetCard.mp hC).2.le.trans (by omega))

/-- **A large erasure list for every visible set.** For any finite code $C$ of length $n$ over
a finite nonempty alphabet of size $q$, every fixed visible set $T$ of size $s$ has a visible
assignment with at least $|C|/q^s$ compatible codewords. The product form avoids rounding.
Thus the result also covers an empty code or no visible positions.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.14(4), p. 156, asks for exponential list size
above the visible rate. The averaging lower bound for every fixed visible set, including empty
cases, is proved here. -/
theorem exists_large_fiber [Nonempty A] (C : Finset (Fin n → A)) (T : Finset (Fin n)) :
    ∃ y : T → A, C.card ≤ Fintype.card A ^ T.card * (fiber C T y).card := by
  obtain ⟨y, _, hy⟩ := univ.exists_max_image (fun y : T → A ↦ (fiber C T y).card) univ_nonempty
  refine ⟨y, ?_⟩
  have h := card_eq_sum_card_fiberwise (s := C) (t := univ)
    (f := fun x j ↦ x (j : T)) (fun _ _ ↦ mem_univ _)
  exact h.trans_le ((sum_le_sum fun b hb ↦ hy b hb).trans_eq (by simp))

/-- **A large list for each visibility pattern.**
Let $C$ be a finite code on a nonempty finite alphabet with decidable equality and $q$
letters. Given a set of $s$ visible coordinates, if $|C|\ge q^{s+g}$ for a natural $g$, some
assignment on these coordinates extends to at least $q^g$ distinct codewords.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.14(4), p. 156, asks for a
$2^{\Omega_\varepsilon(n)}$ converse. The explicit $q^g$ list at each fixed visibility pattern
is the finite consequence proved here. -/
theorem pow_le_fiber [Nonempty A] (C : Finset (Fin n → A)) (T : Finset (Fin n)) (g : ℕ)
    (hC : Fintype.card A ^ (T.card + g) ≤ C.card) :
    ∃ y : T → A, Fintype.card A ^ g ≤ (fiber C T y).card := by
  obtain ⟨y, hy⟩ := exists_large_fiber C T
  rw [pow_add] at hC
  exact ⟨y, Nat.le_of_mul_le_mul_left (hC.trans hy) (pow_pos Fintype.card_pos _)⟩

open Real MathlibExt.InformationTheory.HammingBallVolume

private theorem log_choose_bound {n s : ℕ} (hn : 0 < n) (hs : s ≤ n) :
    (n.choose s : ℝ) ≤ exp (n * binEntropy ((n - s : ℕ) / (n : ℝ))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have halfBound (j : ℕ) (hj : 2 * j ≤ n) :
      (n.choose j : ℝ) ≤ exp (n * binEntropy (j / (n : ℝ))) := by
    have hfrac : (j : ℝ) / n ≤ 1 - 1 / (2 : ℝ) := by
      apply (div_le_iff₀ hn').mpr
      have : 2 * (j : ℝ) ≤ n := by exact_mod_cast hj
      linarith
    have hterm := single_le_sum (f := fun i ↦ n.choose i) (fun _ _ ↦ Nat.zero_le _)
      (show j ∈ range (j + 1) by simp)
    have hvol := sum_choose_mul_pow_le_exp (q := 2) (n := n) (e := j) (by decide)
      (div_nonneg (Nat.cast_nonneg j) hn'.le) hfrac (by rw [div_mul_cancel₀ _ hn'.ne'])
    exact (Nat.cast_le.mpr hterm).trans (by simpa using hvol)
  by_cases h : 2 * (n - s) ≤ n
  · simpa [Nat.choose_symm hs] using halfBound (n - s) h
  · have hfrac : ((n - s : ℕ) : ℝ) / n = 1 - (s : ℝ) / n := by
      rw [Nat.cast_sub hs, sub_div, div_self hn'.ne']
    rw [hfrac, binEntropy_one_sub]
    exact halfBound s (by omega)

/-- **Erasure-list achievability with an entropy rate bound.**
Fix a finite alphabet of size $q\ge2$ with decidable equality. Take natural $L,n,s,k$ with
$n>0$, $s\le n$ and $k\le n$. Set $\rho=\max\{n-s,0\}/n$, and write $h(\rho)$ for the binary
entropy in nats. If $k/n<[L(1-\rho)-h(\rho)/\ln q]/(L+1)$, there is a code of exactly $q^k$
words for which at most $L$ codewords agree with any assignment on any set of at least $s$
coordinates.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.14(2), p. 155, asks for rate
$L(1-\rho)/(L+1)-H_q(\rho)/L-\gamma$. Here a different finite strict criterion uses binary
entropy in nats divided by $\ln q$ and by $L+1$, and gives exactly $q^k$ words. -/
theorem exists_code_of_entropy (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A]
    (hq : 2 ≤ Fintype.card A) {n s k L : ℕ} (hn : 0 < n) (hs : s ≤ n) (hk : k ≤ n)
    (h : n * binEntropy ((n - s : ℕ) / (n : ℝ)) + (L + 1 : ℝ) * k * log (Fintype.card A) <
      s * (L : ℝ) * log (Fintype.card A)) :
    ∃ C : Finset (Fin n → A), C.card = Fintype.card A ^ k ∧ ∀ T : Finset (Fin n), s ≤ T.card →
      ∀ y : T → A, (fiber C T y).card ≤ L := by
  let q := Fintype.card A
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hp (j : ℕ) : exp (j * log q) = (q : ℝ) ^ j := by rw [exp_nat_mul, exp_log hq']
  have hnat : n.choose s * (q ^ k).choose (L + 1) < q ^ (s * L) := by
    have h1 : ((q ^ k).choose (L + 1) : ℝ) ≤ (q : ℝ) ^ (k * (L + 1)) := by
      exact_mod_cast (Nat.choose_le_pow (q ^ k) (L + 1)).trans_eq (pow_mul q k _).symm
    have h2 := mul_le_mul (log_choose_bound hn hs) h1 (Nat.cast_nonneg _) (exp_pos _).le
    rw [← hp, ← exp_add] at h2
    have hexp : n * binEntropy ((n - s : ℕ) / (n : ℝ)) + (k * (L + 1) : ℕ) * log q <
        (s * L : ℕ) * log q := by push_cast; dsimp [q]; linarith only [h]
    exact_mod_cast h2.trans_lt ((exp_lt_exp.mpr hexp).trans_eq (hp _))
  obtain ⟨C, hC, good⟩ := exists_erasure_code A hs (Nat.pow_le_pow_right Fintype.card_pos hk) hnat
  refine ⟨C, hC, fun T hT y ↦ ?_⟩
  obtain ⟨S, hST, hS⟩ := exists_subset_card_eq hT
  apply (card_le_card (t := fiber C S (fun j ↦ y ⟨j, hST j.property⟩)) ?_).trans (good S hS _)
  intro x hx
  obtain ⟨hxC, hy⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hxC, funext fun j ↦ congrFun hy ⟨j, hST j.property⟩⟩

/-- **Rate-gap converse for arbitrary erasures.**
For a finite length-$n$ code $C$ over a $q$-letter alphabet with $q\ge2$ and decidable
equality, fix any visible set $T$ with $s$ positions. Let $g$ be real. If $|C|\ge q^{s+gn}$
then some assignment on $T$ is consistent with at least $q^{gn}$ codewords. In particular a
fixed positive gap $g$ above the visible rate forces exponential growth as the block length
increases.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.14(4), p. 156, asks for exponential list growth
above rate $1-\rho$. The explicit real-exponent bound $q^{gn}$ for every fixed visible set is
proved here. -/
theorem rpow_le_fiber [Nonempty A] (hq : 2 ≤ Fintype.card A) (C : Finset (Fin n → A))
    (T : Finset (Fin n)) {γ : ℝ}
    (hC : (Fintype.card A : ℝ) ^ (T.card + γ * n) ≤ C.card) :
    ∃ y : T → A, (Fintype.card A : ℝ) ^ (γ * n) ≤ (fiber C T y).card := by
  have hq' : (0 : ℝ) < Fintype.card A := by exact_mod_cast (show 0 < Fintype.card A by omega)
  obtain ⟨y, hy⟩ := exists_large_fiber C T
  refine ⟨y, le_of_mul_le_mul_left (a := (Fintype.card A : ℝ) ^ T.card) ?_ (pow_pos hq' _)⟩
  rw [rpow_add hq', rpow_natCast] at hC
  exact hC.trans (by exact_mod_cast hy)

end MathlibExt.Combinatorics.Coding.RandomErasureLists
