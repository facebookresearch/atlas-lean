/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.ListDecoding
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp

/-!
# Shared supports force large Hamming lists

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.19(1), p. 157. The exercise asks for a cardinality
obstruction for an exactly prescribed weight fraction and suggests using a large common
intersection. Here finite distinct-word sampling and explicit centers prove a version with an
inequality on that fraction.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace MathlibExt.Combinatorics.Coding.ConstantWeightListObstruction

open Finset ListDecoding

variable {A : Type*} [Zero A] [DecidableEq A] {n w e L : ℕ}

/-- **Common nonzero coordinates.**
For a finite family of length-$n$ words over an alphabet with a zero symbol, collect the
coordinates where every member is nonzero. The nonzero symbols themselves need not agree.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.19(1), p. 157 (common support). -/
@[expose] def shared (T : Finset (Fin n → A)) := univ.filter fun i ↦ ∀ x ∈ T, x i ≠ 0

private lemma mem_shared {T : Finset (Fin n → A)} {i : Fin n} :
    i ∈ shared T ↔ ∀ x ∈ T, x i ≠ 0 := by simp [shared]

/-- **Center constructed from common support.**
For a set $T$ of length-$n$ words all of weight $w$, let $e\le w$. If at least $|T|(w-e)$
coordinates are nonzero on every word, some center is within Hamming distance $e$ of every word
in $T$. Disjoint blocks of $w-e$ coordinates copy the respective words, even over a nonbinary
alphabet; changing the zero center anywhere in the common support never adds a disagreement.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.19(1), p. 157. The hint concerns common support.
Here a center for nonbinary words is constructed by copying disjoint groups of w−e coordinates,
without assuming their nonzero symbols agree. -/
theorem exists_center (T : Finset (Fin n → A)) (hw : ∀ x ∈ T, hammingNorm x = w)
    (h : T.card * (w - e) ≤ (shared T).card) : ∃ y, ∀ x ∈ T, hammingDist y x ≤ e := by
  classical
  let P := ↥T × Fin (w - e)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := P) (β := ↥(shared T)) (by simpa [P])
  let owner (i : Fin n) := ∃ p : P, (f p).val = i
  let y (i : Fin n) : A := if h : owner i then h.choose.1.val i else 0
  have copy (p : P) : y (f p).val = p.1.val (f p).val := by
    have hh : owner (f p).val := ⟨p, rfl⟩
    have he : hh.choose = p := f.injective (Subtype.ext hh.choose_spec)
    unfold y
    rw [dite_eq_left hh, he]
  refine ⟨y, fun x hx ↦ ?_⟩
  let z (i : Fin (w - e)) : Fin n := (f (⟨x, hx⟩, i)).val
  let Z := univ.image z
  let S := univ.filter (fun i ↦ x i ≠ 0)
  have hZS : Z ⊆ S := by
    intro i hi; obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (f (⟨x, hx⟩, j)).prop).2 x hx⟩
  have hz : Z.card = w - e := by
    rw [show Z = univ.image z from rfl, card_image_of_injective, card_univ, Fintype.card_fin]
    exact fun i j hh ↦ congrArg Prod.snd (f.injective (Subtype.ext hh))
  have hsub : univ.filter (fun i ↦ y i ≠ x i) ⊆ S \ Z := by
    intro i hi
    have hn := (mem_filter.mp hi).2
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · by_cases ho : owner i
      · obtain ⟨p, rfl⟩ := ho; exact (mem_filter.mp (f p).prop).2 x hx
      · simpa [y, ho, ne_comm] using hn
    · intro hZ; obtain ⟨j, _, rfl⟩ := mem_image.mp hZ
      exact hn (copy (⟨x, hx⟩, j))
  have hb := card_le_card hsub
  rw [card_sdiff_of_subset hZS, hz, show S.card = w from hw x hx] at hb
  change hammingDist y x ≤ w - (w - e) at hb
  omega

/-- **Binary common-support certificate.**
If length-$n$ binary words of weight $w$ have at least $w-e$ common ones, for $e\le w$, a
single radius-$e$ ball contains all of them. Here the same $w-e$ positions can serve every word,
because the sole nonzero binary symbol is one.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.19(1), p. 157. The exercise asks for the
constant-weight bound over q letters. Here in the binary case only w−e common one-positions are
needed because the same nonzero symbol serves every word. -/
theorem binary_center (T : Finset (Fin n → Fin 2)) (hw : ∀ x ∈ T, hammingNorm x = w)
    (h : w - e ≤ (shared T).card) : ∃ y, ∀ x ∈ T, hammingDist y x ≤ e := by
  obtain ⟨B, hB, hb⟩ := exists_subset_card_eq h
  let y (i : Fin n) : Fin 2 := if i ∈ B then 1 else 0
  refine ⟨y, fun x hx ↦ ?_⟩
  let S := univ.filter fun i ↦ x i ≠ 0
  have hsub : B ⊆ S := fun i hi ↦ mem_filter.mpr ⟨mem_univ _, mem_shared.mp (hB hi) x hx⟩
  have he : univ.filter (fun i ↦ y i ≠ x i) = S \ B := by
    ext i
    by_cases hi : i ∈ B
    · have hn := (mem_filter.mp (hsub hi)).2
      have hone := (by decide : ∀ a : Fin 2, a ≠ 0 → a = 1) (x i) hn
      simp [y, hi, hone]
    · simp [y, hi, S, ne_comm]
  change (univ.filter (fun i ↦ y i ≠ x i)).card ≤ e
  rw [he, card_sdiff_of_subset hsub, hb, show S.card = w from hw x hx]
  omega

private lemma repeated (b j : ℕ) :
    b ^ (j + 1) ≤ b.descFactorial (j + 1) + (j + 1).choose 2 * b ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.mul_le_mul_right b ih
    have hb : b ≤ b - (j + 1) + (j + 1) := by omega
    have hx := Nat.mul_le_mul_right (b.descFactorial (j + 1)) hb
    have hy := Nat.mul_le_mul_left (j + 1) (b.descFactorial_le_pow (j + 1))
    rw [Nat.descFactorial_succ, Nat.choose_succ_succ _ 1, Nat.choose_one_right]
    nlinarith [pow_succ b (j + 1), pow_succ b j]

/-- **Exact total common support over distinct samples.**
For a finite code $C$ and a natural $L$, write $b_i$ for the number of its words nonzero at $i$.
The sum of the common support sizes over all $L$-element subsets of $C$ equals
$\sum_i\binom{b_i}{L}$. For $L\le|C|$, dividing by $\binom{|C|}{L}$ gives the expectation
for a uniformly chosen subset without replacement. No common-weight assumption is needed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.19(1), p. 157. The hint gives a
common-intersection existence argument. Here counting all distinct L-subsets yields exactly the
sum over positions of binom(b_i,L), without assuming equal weights. -/
theorem total_shared (C : Finset (Fin n → A)) (L : ℕ) :
    (∑ S ∈ C.powersetCard L, (shared S).card) = ∑ i, (#{x ∈ C | x i ≠ 0}).choose L := by
  classical
  let U := C.powersetCard L
  have hf i : U.filter (fun S ↦ ∀ x ∈ S, x i ≠ 0) =
      (C.filter (fun x ↦ x i ≠ 0)).powersetCard L := by
    ext S
    simp only [U, mem_filter, mem_powersetCard]
    exact ⟨fun ⟨⟨hs, hc⟩, hn⟩ ↦ ⟨fun x hx ↦ mem_filter.mpr ⟨hs hx, hn x hx⟩, hc⟩,
      fun ⟨hs, hc⟩ ↦ ⟨⟨hs.trans (filter_subset ..), hc⟩, fun x hx ↦ (mem_filter.mp (hs hx)).2⟩⟩
  calc
    _ = ∑ i, #{S ∈ U | ∀ x ∈ S, x i ≠ 0} := by simp only [shared, card_filter]; rw [sum_comm]
    _ = _ := by simp [hf]

/-- **Common support under sampling without replacement.**
Let $C$ contain $M>0$ distinct words of length $n>0$, all of weight $w$. For $1\le L\le M$,
some $L$-element subset has at least $n(w/n)^L-n\binom L2/M$ common nonzero positions. Each
coordinate of degree $b$ contributes $\binom bL$ subsets, so no repeated word can be a witness.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.19(1), p. 157. The exercise suggests forcing a
common intersection. Here sampling without replacement gives a finite bound n(w/n)^L−n
binom(L,2)/M for some L distinct words. -/
theorem large_shared (C : Finset (Fin n → A)) (hw : ∀ x ∈ C, hammingNorm x = w)
    (hn : 0 < n) (hL : 0 < L) (hM : L ≤ C.card) :
    ∃ T ∈ C.powersetCard L,
      n * (w / n : ℝ) ^ L - n * (L.choose 2 : ℝ) / C.card ≤ (shared T).card := by
  classical
  let deg (i : Fin n) := #{x ∈ C | x i ≠ 0}
  let M := C.card
  let U := C.powersetCard L
  obtain ⟨T, hT, hmax⟩ :=
    exists_max_image U (fun S ↦ (shared S).card) (powersetCard_nonempty.mpr hM)
  have count : ∑ i, (deg i).choose L = ∑ S ∈ U, (shared S).card := (total_shared C L).symm
  have hsum : ∑ i, deg i = M * w := by
    simp only [deg, card_filter]; rw [sum_comm]
    change ∑ x ∈ C, ∑ i, (if x i ≠ 0 then 1 else 0) = _
    have he x (hx : x ∈ C) : (∑ i, if x i ≠ 0 then 1 else 0) = w := by
      simpa only [hammingNorm, card_filter] using hw x hx
    rw [sum_congr rfl he]; simp [M]
  have maxCount : ∑ i, (deg i).descFactorial L ≤ M ^ L * (shared T).card := calc
    _ = L.factorial * ∑ i, (deg i).choose L := by
      simp [mul_sum, Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ L.factorial * ∑ _S ∈ U, (shared T).card := Nat.mul_le_mul_left _ (count ▸ sum_le_sum hmax)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id, U, card_powersetCard, ← Nat.mul_assoc,
        ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow ..)
  have moment : ∑ i, deg i ^ L ≤ M ^ L * (shared T).card + n * (L.choose 2 * M ^ (L - 1)) := calc
    _ ≤ ∑ i, ((deg i).descFactorial L + L.choose 2 * M ^ (L - 1)) := by
      apply sum_le_sum; intro i _
      have hp := repeated (deg i) (L - 1)
      rw [Nat.sub_add_cancel hL] at hp
      exact hp.trans (by gcongr; exact card_filter_le ..)
    _ ≤ _ := by simpa [sum_add_distrib] using maxCount
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm' : 0 < (M : ℝ) := by exact_mod_cast hL.trans_le hM
  have hj := (convexOn_pow (𝕜 := ℝ) L).map_sum_le (t := (univ : Finset (Fin n)))
    (w := fun _ ↦ 1 / (n : ℝ)) (p := fun i ↦ (deg i : ℝ)) (fun _ _ ↦ by positivity)
    (by simp [hn'.ne']) (fun i _ ↦ Nat.cast_nonneg _)
  simp only [smul_eq_mul, ← mul_sum] at hj
  have he : ∑ i, (deg i : ℝ) = M * (w : ℝ) := by exact_mod_cast hsum
  rw [he] at hj
  have hpow : (M : ℝ) ^ (L - 1) * M = (M : ℝ) ^ L := by rw [← pow_succ, Nat.sub_add_cancel hL]
  have hmom : ∑ i, (deg i : ℝ) ^ L ≤
      (M : ℝ) ^ L * (shared T).card + n * (L.choose 2 * (M : ℝ) ^ (L - 1)) := by
    exact_mod_cast moment
  refine ⟨T, hT, ?_⟩
  change n * (w / n : ℝ) ^ L - n * (L.choose 2 : ℝ) / M ≤ _
  have hh : (w / n : ℝ) ^ L * M ^ L ≤ (1 / n : ℝ) *
      ((M : ℝ) ^ L * (shared T).card + n * (L.choose 2 * (M : ℝ) ^ (L - 1))) := by
    rw [← mul_pow, show (w / n : ℝ) * M = 1 / n * (M * w) by ring]
    exact hj.trans (mul_le_mul_of_nonneg_left hmom (by positivity))
  apply sub_le_iff_le_add.mpr
  apply (mul_le_mul_iff_left₀ (show 0 < (M : ℝ) ^ L by positivity)).mp
  have hkey := (mul_le_mul_of_nonneg_left hh hn'.le)
  rw [← mul_assoc (n : ℝ) (1 / n), mul_one_div_cancel hn'.ne', one_mul] at hkey
  calc
    _ ≤ _ := (le_of_eq (mul_assoc ..)).trans hkey
    _ = _ := by rw [add_mul, ← hpow]; field_simp

/-- **A radius-$e$ list forced by support density.**
Let $M$ distinct words have length $n>0$, common weight $w$, and $1\le L\le M$. For $e\le w$,
if $L(w-e)+n\binom L2/M\le n(w/n)^L$, then some closed radius-$e$ ball contains at least $L$
words from the family. Words with equal support but different labels remain distinct.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.19(1), p. 157. The exercise asks for the final
cardinality obstruction. Here an explicit inequality on n,w,e,M,L is proved sufficient to build
one closed ball containing L distinct words, also when nonbinary words have the same support. -/
theorem force_list (C : Finset (Fin n → A)) (hw : ∀ x ∈ C, hammingNorm x = w)
    (hn : 0 < n) (hL : 0 < L) (hM : L ≤ C.card) (he : e ≤ w)
    (h : (L : ℝ) * (w - (e : ℝ)) + n * (L.choose 2 : ℝ) / C.card ≤ n * (w / n : ℝ) ^ L) :
    ∃ y, L ≤ #{x ∈ C | hammingDist y x ≤ e} := by
  obtain ⟨T, hT, hb⟩ := large_shared C hw hn hL hM
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hT
  have hsize : T.card * (w - e) ≤ (shared T).card := by
    rw [hcard]
    have hh : (L : ℝ) * ((w - e : ℕ) : ℝ) ≤ (shared T).card := by rw [Nat.cast_sub he]; linarith
    exact_mod_cast hh
  obtain ⟨y, hy⟩ := exists_center T (fun x hx ↦ hw x (hsub hx)) hsize
  exact ⟨y, hcard ▸ card_le_card (fun x hx ↦ mem_filter.mpr ⟨hsub hx, hy x hx⟩)⟩

/-- **Constant-weight list-size obstruction.**
Let $C$ be a nonempty set of distinct length-$n$ words over an alphabet with a zero symbol,
$n>0$, all of weight $0<w\le n$. Write $\lambda=w/n$ and $\rho=e/n$, where $0\le e\le w$ is
an integer. For $L\ge1$, assume $\lambda\le\rho+\rho^L/(2L)$, including equality as in the
exercise. If every radius-$e$ Hamming ball meets $C$ in at most $L-1$ words, then
$|C|<2L^2/\lambda^L$. No asymptotic rate bound is asserted.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.19(1), p. 157. The exercise asks for |C|<2L²/λ^L
at λ=ρ+ρ^L/(2L). Here the same strict cardinality bound is proved at integral error radius for
0<λ≤ρ+ρ^L/(2L) and list cap L−1; the asymptotic claims of parts (2)–(3) are not asserted. -/
theorem card_bound (C : Finset (Fin n → A)) (hw : ∀ x ∈ C, hammingNorm x = w)
    (hn : 0 < n) (hwpos : 0 < w) (hwn : w ≤ n) (he : e ≤ w) (hL : 0 < L)
    (hgap : (w / n : ℝ) ≤ (e / n : ℝ) + (e / n : ℝ) ^ L / (2 * L))
    (hdec : IsListDecodable C e (L - 1)) : (C.card : ℝ) < 2 * L ^ 2 / (w / n : ℝ) ^ L := by
  let lam := (w / n : ℝ)
  let rho := (e / n : ℝ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl' : (0 : ℝ) < L := by exact_mod_cast hL
  have hl1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hlam1 : lam ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hwn)
  have hp : 0 < lam ^ L := pow_pos hlam _
  by_contra! hbig
  change 2 * (L : ℝ) ^ 2 / lam ^ L ≤ C.card at hbig
  have hprod := (div_le_iff₀ hp).mp hbig
  have hpow := pow_le_one₀ hlam.le hlam1 (n := L)
  have hML : L ≤ C.card := by
    have hh := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg C.card : (0 : ℝ) ≤ _)
    exact_mod_cast (show (L : ℝ) ≤ C.card by nlinarith [mul_nonneg (sub_nonneg.mpr hl1) hl'.le])
  have hM : (0 : ℝ) < C.card := by exact_mod_cast hL.trans_le hML
  have hc : (L.choose 2 : ℝ) / C.card ≤ lam ^ L / 2 := by
    apply (div_le_iff₀ hM).mpr
    rw [Nat.cast_choose_two]
    nlinarith [sq_nonneg (L : ℝ)]
  have hr0 : 0 ≤ rho := div_nonneg (Nat.cast_nonneg _) hn'.le
  have hrl : rho ^ L ≤ lam ^ L := pow_le_pow_left₀ hr0
    (div_le_div_of_nonneg_right (by exact_mod_cast he) hn'.le) _
  change lam ≤ rho + rho ^ L / (2 * L) at hgap
  have hd : (lam - rho) * (2 * L) ≤ lam ^ L :=
    ((le_div_iff₀ (by positivity)).mp (by linarith only [hgap])).trans hrl
  have hh := mul_le_mul_of_nonneg_left hd hn'.le
  have hw₁ : n * lam = (w : ℝ) := by dsimp [lam]; field_simp
  have he₁ : n * rho = (e : ℝ) := by dsimp [rho]; field_simp
  have hh' : (L : ℝ) * (w - (e : ℝ)) ≤ n * lam ^ L / 2 := by
    rw [← hw₁, ← he₁]; linarith only [hh]
  obtain ⟨y, hy⟩ := force_list C hw hn hL hML he (by
    change _ ≤ n * lam ^ L
    rw [mul_div_assoc (n : ℝ) (L.choose 2 : ℝ)]
    linarith only [hh', mul_le_mul_of_nonneg_left hc hn'.le])
  exact (Nat.not_succ_le_self (L - 1)) (by have := hdec y; omega)

end MathlibExt.Combinatorics.Coding.ConstantWeightListObstruction
