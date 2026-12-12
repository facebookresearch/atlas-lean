/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import MathlibExt.Combinatorics.Additive.BoundedSubsetSums
import all MathlibExt.Combinatorics.Additive.BoundedSubsetSumsMixedSign
import all MathlibExt.Combinatorics.Additive.YangChen
import Mathlib.Tactic.LinearCombination

/-!
# Extremal mixed-sign subset sums with zero

Mistri's Theorem 11 treats a set with $1\le n\le p$ negative and positive elements, respectively,
and zero. With $k=n+p+1$, its cutoffs satisfy $1\le\alpha\le k-2$, $0\le\beta\le k-2$ and
$\alpha+\beta\le k-1$. Equality holds exactly for the positive dilations of $[-n,p]$.

Source: Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*,
INTEGERS 24 (2024), A116, Theorem 11, pp. 20–21,
<https://math.colgate.edu/~integers/y116/y116.pdf#page=20>. The paper splits the proof by size.
Here one gap comparison works in all three cases: zero is an interior coordinate with room
for a repeated entry, so the gaps on either side of zero can be compared even at size three.
For the converse the padded sums have a fixed number $h$ of terms; their index sums undergo the
single injective map $x\mapsto d(x-nh)$. Translation of arbitrary variable-size subset sums
need not preserve their cardinality.
-/

namespace MetaMathlibExt
namespace MixedZeroInverse

open Finset YangChen
open scoped Pointwise

variable {k h : ℕ}

-- At the minimum cardinality, cutting at two distinct weights cannot leave the same
-- index sum on both sides: the two disjoint parts would together exceed the bound.
private lemma rank_lt {r : Fin k → ℕ} {a : Fin k → ℤ} (hr : ∀ i, 0 < r i)
    (hh : 0 < h) (ht : h < ∑ i, r i) (ha : StrictMono a)
    (extreme : (generalizedHFoldSumset a r h).card = (generalizedHFoldSumset idx r h).card)
    {s t : Fin k → ℕ} (hs : Feasible r h s) (ht' : Feasible r h t) (lt : weight a s < weight a t) :
    weight idx s < weight idx t := by
  obtain ⟨lo, hlo, _, left⟩ := exists_packed (Equiv.refl _) r h ht.le idx 0 (by simp)
  obtain ⟨hi, hhi, _, right⟩ := exists_packed Fin.revPerm r h ht.le (-idx) (1 - k) (by
    intro i; simp only [Pi.neg_apply, idx, Fin.revPerm_apply, Fin.val_rev]; omega)
  simp only [weight_neg, neg_le_neg_iff] at right
  have sub : generalizedHFoldSumset idx r h ⊆ Icc (weight idx lo) (weight idx hi) := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_sumset.mp hx
    exact mem_Icc.mpr ⟨left v hv, right v hv⟩
  have bound := card_le_card sub
  rw [Int.card_Icc] at bound
  let S := generalizedHFoldSumset a r h
  let L := S.filter (· ≤ weight a s)
  let U := S.filter (weight a t ≤ ·)
  have dis : Disjoint L U := disjoint_left.mpr fun _ hx hy =>
    lt.not_ge ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2)
  have total : L.card + U.card ≤ S.card := by
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
  have ls := left s hs
  have tu := right t ht'
  have low := count_steps_below hr ht ha hs hlo (weight idx s - weight idx lo).toNat (by omega)
  have high := count_steps hr hh ha hhi (weight idx hi - weight idx t).toNat t ht' (by omega)
  change _ ≤ L.card at low
  change _ ≤ U.card at high
  change _ ≤ (generalizedHFoldSumset a r h).card at total
  omega

private def two (i j x : Fin k) : ℕ := (if x = i then 1 else 0) + (if x = j then 1 else 0)

private lemma pair_weight (b : Fin k → ℤ) (v : Fin k → ℕ) (i j : Fin k) :
    weight b (v + two i j) = weight b v + b i + b j := by
  simp [weight, two, Pi.add_apply, Nat.cast_add, mul_add, mul_ite, apply_ite Nat.cast,
    sum_add_distrib, add_assoc]

-- Reserve four slots (not necessarily four coordinates). Put the remaining h−2 terms
-- in the same slots in both sums and compare the inner pair against the outer pair.
private lemma pair_swap {r : Fin k → ℕ} {a : Fin k → ℤ} (hr : ∀ i, 0 < r i)
    (hh : 2 ≤ h) (ht : h + 2 ≤ ∑ i, r i) (ha : StrictMono a)
    (extreme : (generalizedHFoldSumset a r h).card = (generalizedHFoldSumset idx r h).card)
    (i j u v : Fin k) (deg : i.val + v.val = j.val + u.val)
    (room : ∀ x, two i v x + two j u x ≤ r x) : a j - a i = a v - a u := by
  let cut (x : Fin k) := two i v x + two j u x
  let rem (x : Fin k) := r x - cut x
  have sz : ∑ x, cut x = 4 := by simp [cut, two, sum_add_distrib]
  have avail : h - 2 ≤ ∑ x, rem x := by
    rw [show (∑ x, rem x) = (∑ x, r x) - ∑ x, cut x from sum_tsub_distrib _ (fun x _ => room x), sz]
    omega
  obtain ⟨t, ft, _, _⟩ := exists_packed (Equiv.refl _) rem (h - 2) avail idx 0 (by simp)
  have fit (p q : Fin k) (le : ∀ x, two p q x ≤ cut x) : Feasible r h (t + two p q) := by
    constructor
    · intro x
      have cap : t x ≤ r x - cut x := ft.1 x
      have rc : cut x ≤ r x := room x
      have pq := le x
      change t x + two p q x ≤ r x
      omega
    · simp [Pi.add_apply, two, sum_add_distrib, ft.2]; omega
  have f₁ := fit i v (fun x => Nat.le_add_right ..)
  have f₂ := fit j u (fun x => Nat.le_add_left ..)
  have eq : weight idx (t + two i v) = weight idx (t + two j u) := by
    simp only [pair_weight, idx]; omega
  have cmp := @rank_lt k h r a hr (by omega) (by omega) ha extreme
  have same : weight a (t + two i v) = weight a (t + two j u) :=
    le_antisymm (le_of_not_gt fun lt => (cmp f₂ f₁ lt).ne eq.symm)
      (le_of_not_gt fun lt => (cmp f₁ f₂ lt).ne eq)
  simp only [pair_weight] at same; omega

private lemma compare_gaps {a : Fin k → ℤ} {r : Fin k → ℕ} (hr : ∀ i, 0 < r i)
    (hh : 2 ≤ h) (ht : h + 2 ≤ ∑ i, r i) (ha : StrictMono a)
    (extreme : (generalizedHFoldSumset a r h).card = (generalizedHFoldSumset idx r h).card)
    (i j u v : Fin k) (ij : j.val = i.val + 1) (uv : v.val = u.val + 1)
    (sep : j ≤ u) (touch : j = u → 2 ≤ r j) : a j - a i = a v - a u := by
  apply pair_swap hr hh ht ha extreme i j u v (by omega)
  have hj : i < j := Fin.mk_lt_mk.mpr (by omega)
  have hv : u < v := Fin.mk_lt_mk.mpr (by omega)
  have iu := hj.trans_le sep; have jv := sep.trans_lt hv
  have iv := iu.trans hv
  intro x
  by_cases xj : x = j
  · subst x; by_cases ju : j = u
    · subst u; simpa [two, hj.ne', jv.ne] using touch rfl
    · simpa [two, hj.ne', jv.ne, ju] using (show 1 ≤ r j from hr j)
  · by_cases xi : x = i
    · subst x; simpa [two, hj.ne, iu.ne, iv.ne] using (show 1 ≤ r i from hr i)
    · by_cases xu : x = u
      · subst x; simpa [two, xi, xj, hv.ne] using (show 1 ≤ r u from hr u)
      · by_cases xv : x = v
        · subst x; simpa [two, xi, xj, xu] using (show 1 ≤ r v from hr v)
        · simp [two, xi, xj, xu, xv]


-- The two gaps incident to zero can be compared even when they touch. Every gap
-- strictly to one side is disjoint from the incident gap on the other side.
private lemma centered {n p extra : ℕ} (z : Fin (n + p + 1)) (hz : z.val = n)
    (hn : 0 < n) (hp : 0 < p) (he : 0 < extra) (hh : 2 ≤ h) (ht : h + 2 ≤ n + p + 1 + extra)
    (a : Fin (n + p + 1) → ℤ) (ha : StrictMono a) (az : a z = 0)
    (ex : (generalizedHFoldSumset a (paddedCapacity z extra) h).card =
      (generalizedHFoldSumset idx (paddedCapacity z extra) h).card) :
    ∃ d : ℤ, 0 < d ∧ ∀ i, a i = d * ((i.val : ℤ) - n) := by
  have enough : h + 2 ≤ ∑ i, paddedCapacity z extra i := by
    simpa [paddedCapacity, sum_add_distrib, sum_ite_eq'] using ht
  let gap (i : ℕ) (hi : i < n + p) := a ⟨i + 1, by omega⟩ - a ⟨i, by omega⟩
  have compare (i j : ℕ) (sep : i + 1 ≤ j) (lt : j < n + p) (cross : i + 1 = j → j = n) :
      gap i (by omega) = gap j lt := by
    refine compare_gaps (fun i => by simp [paddedCapacity]) hh enough ha ex _ _ _ _ rfl rfl sep ?_
    intro eq
    have e : i + 1 = j := congrArg Fin.val eq
    have pivot : (⟨i + 1, by omega⟩ : Fin (n + p + 1)) = z := Fin.ext (by dsimp; omega)
    simp [pivot, paddedCapacity]; omega
  let d := gap n (by omega)
  have mid : gap (n - 1) (by omega) = d := compare (n - 1) n (by omega) (by omega) (by simp)
  have steps (i) (hi : i < n + p) : gap i hi = d := by
    rcases lt_trichotomy i n with left | rfl | right
    · exact compare i n (by omega) (by omega) (by simp)
    · rfl
    · exact (compare (n - 1) i (by omega) hi (by omega)).symm.trans mid
  have pos : 0 < d := sub_pos.mpr (ha (show (⟨n, by omega⟩ : Fin (n + p + 1)) < ⟨n + 1, by omega⟩
    from Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
  have linear (i : ℕ) (hi : i < n + p + 1) : a ⟨i, hi⟩ = a 0 + d * i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step := steps i (by omega); dsimp only [gap] at step
      have prev := ih (by omega)
      push_cast; linear_combination prev + step
  have off := linear z.val z.isLt
  rw [Fin.eta, az, hz] at off
  exact ⟨d, pos, fun i => by linear_combination linear i.val i.isLt - off⟩

private def progression (n p : ℕ) (d : ℤ) (i : Fin (n + p + 1)) := d * ((i.val : ℤ) - n)

private lemma progression_image (n p : ℕ) (d : ℤ) :
    univ.image (progression n p d) = d • Icc (-(n : ℤ)) (p : ℤ) := by
  rw [smul_finset_def]; ext x
  simp only [mem_image, mem_univ, true_and, mem_Icc, smul_eq_mul, progression]
  constructor
  · rintro ⟨i, rfl⟩
    have := i.isLt
    exact ⟨(i.val : ℤ) - n, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨v, ⟨lo, hi⟩, rfl⟩
    refine ⟨⟨(v + n).toNat, by omega⟩, ?_⟩
    congr 1; dsimp; omega

-- On h-term sums this affine reindexing is the injective map x ↦ d(x−nh).
private lemma progression_card (n p h : ℕ) (d : ℤ) (hd : 0 < d) (r : Fin (n + p + 1) → ℕ) :
    (generalizedHFoldSumset (progression n p d) r h).card =
      (generalizedHFoldSumset idx r h).card := by
  let f (x : ℤ) := d * (x - (n : ℤ) * h)
  have eval (s : Fin (n + p + 1) → ℕ) (hs : Feasible r h s) :
      weight (progression n p d) s = f (weight idx s) := by
    simp only [weight, progression, mul_assoc, sub_mul, ← mul_sum, sum_sub_distrib, f, idx]
    rw [← Nat.cast_sum, hs.2]
  have image : generalizedHFoldSumset (progression n p d) r h =
      (generalizedHFoldSumset idx r h).image f := by
    ext x; rw [mem_sumset, mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, mem_sumset.mpr ⟨s, hs, rfl⟩, (eval s hs).symm⟩
    · rintro ⟨_, hy, rfl⟩; obtain ⟨s, hs, rfl⟩ := mem_sumset.mp hy
      exact ⟨s, hs, eval s hs⟩
  rw [image, card_image_of_injective]
  intro x y eq; dsimp [f] at eq
  have := mul_left_cancel₀ hd.ne' eq; omega

end MixedZeroInverse

open Finset YangChen MixedZeroInverse
open scoped Pointwise

/-- **Inverse theorem for subset sums of a mixed-sign set containing zero.** Let $n, p, \alpha,
\beta$ be natural numbers with $1 \le n \le p$, put $k = n + p + 1$, and assume
$1 \le \alpha \le k - 2$, $\beta \le k - 2$ and $\alpha + \beta \le k - 1$. Let $A$ be a finite set
of integers that contains $0$, exactly $n$ negative integers and exactly $p$ positive integers.
Then $|\Sigma^{\beta}_{\alpha}(A)| = L_0(\alpha, \beta, A)$ if and only if
$A = d \cdot \{-n, -n + 1, \dots, p\}$ for some integer $d > 0$. Here $\Sigma^{\beta}_{\alpha}(A)$
is the set of sums of subsets $B \subseteq A$ with $\alpha \le |B| \le |A| - \beta$, and
$L_0(\alpha, \beta, A)$ is the mixed-sign bound with zero, which depends only on $n$, $p$,
$\alpha$ and $\beta$.

The factor $d$ is then the least positive element of $A$.

Source: Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*, INTEGERS 24
(2024), Article A116, Theorem 11 (`integers-2024-A116-thm-11`). -/
public theorem boundedSubsetSums_inverse_mixedSign_zero (A : Finset ℤ) (n p α β : ℕ)
    (hA0 : 0 ∈ A) (hneg : (A.filter (· < 0)).card = n) (hpos : (A.filter (0 < ·)).card = p)
    (hn : 1 ≤ n) (hnp : n ≤ p) (hα : 1 ≤ α) (hα2 : α + 2 ≤ n + p + 1) (hβ : β + 2 ≤ n + p + 1)
    (hαβ : α + β + 1 ≤ n + p + 1) :
    ((boundedSubsetSums α β A).card : ℤ) = mixedSignZeroSubsetSumBound n p α β ↔
      ∃ d : ℤ, 0 < d ∧ A = d • Finset.Icc (-(n : ℤ)) p := by
  let z : Fin (n + p + 1) := ⟨n, by omega⟩
  let h := n + p + 1 - β
  let r := paddedCapacity z (h - α)
  have htot : (∑ i, r i) = n + p + 1 + (h - α) := by simp [r, paddedCapacity, sum_add_distrib]
  have he : 0 < h - α := by dsimp [h]; omega
  have hh : 2 ≤ h := by dsimp [h]; omega
  have ht : h + 2 ≤ n + p + 1 + (h - α) := by omega
  have lower : mixedSignZeroSubsetSumBound n p α β = yangChenBound r h := by
    have shift : h - α = h - (α - 1) - 1 := by omega
    rw [mixedSignZeroSubsetSumBound_eq_triangular n p α β hn hnp hα hαβ]
    dsimp only [r]; rw [shift, yangChenBound_paddedCapacity n p (α - 1) h (by omega)
      (by dsimp [h]; omega)]; rfl
  have canonical := (yangChen_card_generalizedHFoldSumset_ge_and_eq_indices r
    (fun i => by simp [r, paddedCapacity]) h (by omega) (by omega)).2
  have target : ((generalizedHFoldSumset idx r h).card : ℤ) = mixedSignZeroSubsetSumBound n p α β :=
    canonical.trans lower.symm
  have padded (a : Fin (n + p + 1) → ℤ) (ha : StrictMono a) (az : a z = 0) :=
    boundedSubsetSums_eq_padded_of_zero_mem a ha z az α β hα hαβ
  constructor
  · intro eqn
    have neg : ((A.erase 0).filter (· < 0)).card = n := by simpa [filter_erase] using hneg
    have pos : ((A.erase 0).filter (0 < ·)).card = p := by simpa [filter_erase] using hpos
    have size := card_eq_add_of_sign_cards _ (notMem_erase 0 A) neg pos
    rw [card_erase_of_mem hA0] at size
    have nz := card_pos.mpr ⟨0, hA0⟩
    obtain ⟨a, ha, image, az⟩ := exists_strictMono_image_eq_of_zero_mem A z (by omega) hA0 neg
    rw [← image, padded a ha az] at eqn
    obtain ⟨d, hd, arith⟩ := centered z rfl hn (by omega) he hh ht a ha az
      (by exact_mod_cast eqn.trans target.symm)
    have entire : a = progression n p d := funext arith
    exact ⟨d, hd, by rw [← image, entire, progression_image]⟩
  · rintro ⟨d, hd, rfl⟩
    let a := progression n p d
    have ha : StrictMono a := fun i j hij => mul_lt_mul_of_pos_left
      (sub_lt_sub_right (show (i.val : ℤ) < j.val by exact_mod_cast hij) _) hd
    have az : a z = 0 := by simp [a, z, progression]
    rw [← progression_image n p d, padded a ha az, progression_card _ _ _ _ hd]
    exact target

end MetaMathlibExt
