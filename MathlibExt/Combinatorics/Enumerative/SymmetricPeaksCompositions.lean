/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset

/-!
# Symmetric peaks and valleys in compositions

A symmetric peak or valley has equal outer parts. For three-part compositions with a
valley, indexing by the middle part gives a formula for the sum of the depths.
For compositions of `n` with `k > 3` parts, the sum of the symmetric peak heights is
computed by fixing the peak's position and three parts, then choosing the cuts of the
remaining composition.

## References

* Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of Symmetric
  Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65, pp. 1–15,
  Theorem 2(a) (p. 7) and Theorem 4(b).
  <https://math.colgate.edu/~integers/aa65/aa65.pdf>
* Toufik Mansour, Andrés R. Moreno, and José L. Ramírez, *Symmetric and asymmetric peaks in
  compositions*, Online Journal of Analytic Combinatorics 17 (2022), pp. 1–14. Asakly and
  Kezil cite their count of symmetric peaks with a fixed number of parts.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Number of symmetric peaks.** For a finite word $w = w_1 w_2 \cdots w_m$ of natural
numbers, a symmetric peak is a factor $w_i w_{i+1} w_{i+2}$ of three consecutive letters with
$w_i = w_{i+2} < w_{i+1}$. The number of symmetric peaks of $w$ is the number of indices $i$
with $1 \le i \le m - 2$ at which $w$ has a symmetric peak (overlapping peaks all count); it
is $0$ when $m < 3$.

Source: Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of
Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65,
Section 1 (symmetric peaks). -/
def symmetricPeakCount : List ℕ → ℕ
  | a :: b :: c :: t => (if a = c ∧ a < b then 1 else 0) + symmetricPeakCount (b :: c :: t)
  | _ => 0

/-- **Sum of the heights of symmetric peaks.** For a finite word $w = w_1 w_2 \cdots w_m$ of
natural numbers, a symmetric peak is a factor $w_i w_{i+1} w_{i+2}$ of three consecutive
letters with $w_i = w_{i+2} < w_{i+1}$, and its height is $w_{i+1} - w_i$. The symmetric peak
height sum of $w$ is the sum of the heights of the symmetric peaks of $w$ over all indices $i$
with $1 \le i \le m - 2$ at which one occurs; it is $0$ when $m < 3$.

Source: Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of
Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65,
Section 1 (heights of symmetric peaks). -/
def symmetricPeakHeightSum : List ℕ → ℕ
  | a :: b :: c :: t =>
      (if a = c ∧ a < b then b - a else 0) + symmetricPeakHeightSum (b :: c :: t)
  | _ => 0

/-- **Number of symmetric valleys of a word.** For a word $w = w_1 w_2 \cdots w_\ell$ of natural
numbers, a symmetric valley is a position $i$ with $1 < i < \ell$ such that $w_{i-1} = w_{i+1}$
and $w_i < w_{i-1}$, that is, a factor $a\,b\,a$ with $b < a$. The symmetric valley count of $w$
is the number of such positions; in particular it is $0$ when $\ell < 3$.

Source: Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of
Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65,
Section 1 (symmetric valleys). -/
def symmetricValleyCount : List ℕ → ℕ
  | a :: b :: c :: t => (if a = c ∧ b < a then 1 else 0) + symmetricValleyCount (b :: c :: t)
  | _ => 0

/-- **Total depth of the symmetric valleys of a word.** For a word $w = w_1 w_2 \cdots w_\ell$ of
natural numbers, a symmetric valley is a position $i$ with $1 < i < \ell$ such that
$w_{i-1} = w_{i+1}$ and $w_i < w_{i-1}$; its depth is $w_{i-1} - w_i$. The symmetric valley depth
sum of $w$ is the sum of the depths of all its symmetric valleys; in particular it is $0$ when
$\ell < 3$.

Source: Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of
Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65,
Section 1 (depths of symmetric valleys). -/
def symmetricValleyDepthSum : List ℕ → ℕ
  | a :: b :: c :: t =>
      (if a = c ∧ b < a then a - b else 0) + symmetricValleyDepthSum (b :: c :: t)
  | _ => 0

/-- **Symmetric peak examples among the compositions of 5.** The symmetric peak height sums of
the words $1\,3\,1$, $1\,2\,1\,1$, $1\,1\,2\,1$ and $1\,1\,1\,1\,1$ are $2$, $1$, $1$ and $0$
respectively, and the word $1\,3\,1$ has exactly one symmetric peak.

Source: Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of
Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65,
example after Corollary 1. -/
theorem symmetricPeakHeightSum_examples :
    symmetricPeakHeightSum [1, 3, 1] = 2 ∧ symmetricPeakHeightSum [1, 2, 1, 1] = 1 ∧
      symmetricPeakHeightSum [1, 1, 2, 1] = 1 ∧ symmetricPeakHeightSum [1, 1, 1, 1, 1] = 0 ∧
      symmetricPeakCount [1, 3, 1] = 1 := by
  decide

/-- **Symmetric valleys in three compositions of eight.** The word $2\,1\,2\,1\,2$ has two
symmetric valleys and total symmetric valley depth $2$, the word $3\,1\,3\,1$ has total symmetric
valley depth $2$, and the word $3\,2\,3$ has total symmetric valley depth $1$.

Source: Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of
Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65,
example after Corollary 2. -/
theorem symmetricValleyDepthSum_examples :
    symmetricValleyDepthSum [2, 1, 2, 1, 2] = 2 ∧ symmetricValleyCount [2, 1, 2, 1, 2] = 2 ∧
      symmetricValleyDepthSum [3, 1, 3, 1] = 2 ∧ symmetricValleyDepthSum [3, 2, 3] = 1 := by
  decide

/-- **Total depth of symmetric valleys over compositions with three parts.** For every natural
number $n$, the sum, over all compositions $c$ of $n$ with exactly three parts, of the total
depth of the symmetric valleys of the sequence of parts of $c$ equals
$\sum_{m=1}^{\lfloor (n-2)/3 \rfloor} d_m$, where $d_m = (n-3m)/2$ if $n - m$ is even and
$d_m = 0$ otherwise.

Source: Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of
Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65,
Theorem 4(b) (`integers-2026-A65-thm-4`). -/
theorem symmetricValleyDepthSum_compositions_length_three (n : ℕ) :
    ∑ c ∈ Finset.univ.filter (fun c : Composition n => c.length = 3),
        symmetricValleyDepthSum c.blocks =
      ∑ m ∈ Finset.Icc 1 ((n - 2) / 3), if Even (n - m) then (n - 3 * m) / 2 else 0 := by
  rw [← Finset.sum_filter (fun m => Even (n - m))]
  let middles := (Finset.Icc 1 ((n - 2) / 3)).filter (fun m => Even (n - m))
  -- A middle part determines both outer parts.
  let valley (m : ℕ) (hm : m ∈ middles) : Composition n := by
    have hbounds := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    refine ⟨[(n - m) / 2, m, (n - m) / 2], ?_, ?_⟩
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> omega
    · obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hm).2
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
  symm
  refine Finset.sum_bij_ne_zero (fun m hm _ => valley m hm) ?_ ?_ ?_ ?_
  · intro m hm _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  · intro m hm _ k hk _ h
    exact Option.some.inj (congrArg (fun c : Composition n => c.blocks[1]?) h)
  · intro c hc hd
    obtain ⟨a, m, b, hblocks⟩ := List.length_eq_three.mp (Finset.mem_filter.mp hc).2
    by_cases hv : a = b ∧ m < a
    · obtain ⟨rfl, hma⟩ := hv
      have hm : 0 < m := c.blocks_pos (by simp [hblocks])
      have hn := c.blocks_sum
      simp only [hblocks, List.sum_cons, List.sum_nil, Nat.add_zero] at hn
      have hmem : m ∈ middles := by
        simp only [middles, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hm, by omega⟩, a, by omega⟩
      refine ⟨m, hmem, by omega, Composition.ext ?_⟩
      have ha : (n - m) / 2 = a := by omega
      simp [valley, hblocks, ha]
    · simp [hblocks, symmetricValleyDepthSum, hv] at hd
  · intro m hm _
    obtain ⟨hm₁, hm₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have hlt : m < (n - m) / 2 := by omega
    simp [valley, symmetricValleyDepthSum, hlt]
    omega

open Finset in
/-- **Peak heights by starting position.** The height sum of a word is the sum over the
positions where three letters remain, with summand `b - a` for a prefix `a b a` of that suffix
and zero if its outer letters disagree. Natural subtraction gives zero when `b ≤ a`. -/
public theorem symmetricPeakHeightSum_eq_sum_drop (l : List ℕ) :
    symmetricPeakHeightSum l = ∑ i ∈ range (l.length - 2),
      match l.drop i with
      | a :: b :: c :: _ => if a = c then b - a else 0
      | _ => 0 := by
  induction l with
  | nil => simp [symmetricPeakHeightSum]
  | cons a l ih =>
    rcases l with _ | ⟨b, _ | ⟨c, t⟩⟩
    · simp [symmetricPeakHeightSum]
    · simp [symmetricPeakHeightSum]
    rw [show (a :: b :: c :: t).length - 2 = ((b :: c :: t).length - 2) + 1 by simp,
      sum_range_succ']
    simp only [List.drop_zero, List.drop_succ_cons, symmetricPeakHeightSum]
    rw [← ih, add_comm]
    by_cases h : a = c
    · subst c
      by_cases hlt : a < b
      · simp [hlt]
      · simp [hlt, Nat.sub_eq_zero_of_le (by omega : b ≤ a)]
    · simp [h]

open Finset in
private theorem compositionFixedLength_card (s r : ℕ) (hs : 0 < s) (hr : 0 < r) :
    (univ.filter (fun c : Composition s => c.length = r)).card = (s - 1).choose (r - 1) := by
  let e : Composition s ≃ Finset (Fin (s - 1)) :=
    (compositionEquiv s).trans (compositionAsSetEquiv s)
  let lift : Fin (s - 1) ↪ Fin (s + 1) := ⟨fun j => ⟨1 + j.val, by omega⟩,
    fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hcard (c : Composition s) : (e c).card + 1 = c.length := by
    let d := c.toCompositionAsSet
    have hmem (i : Fin (s - 1)) : i ∈ e c ↔ lift i ∈ d.boundaries := by
      change i ∈ {j : Fin (s - 1) | lift j ∈ d.boundaries}.toFinset ↔ _
      simp
    have he : (e c).map lift = (d.boundaries.erase 0).erase (Fin.last s) := by
      ext j
      simp only [mem_map, mem_erase]
      constructor
      · rintro ⟨i, hi, rfl⟩
        refine ⟨?_, ?_, (hmem i).mp hi⟩
        · intro h
          have hh : 1 + i.val = s := congrArg Fin.val h
          omega
        · intro h
          have hh : 1 + i.val = 0 := congrArg Fin.val h
          omega
      · rintro ⟨hLast, hZero, hj⟩
        have hz : j.val ≠ 0 := fun h => hZero (Fin.ext h)
        have hlast : j.val ≠ s := fun h => hLast (Fin.ext h)
        let i : Fin (s - 1) := ⟨j.val - 1, by omega⟩
        have hi : lift i = j := Fin.ext (show 1 + (j.val - 1) = j.val by omega)
        exact ⟨i, (hmem i).mpr (hi ▸ hj), hi⟩
    have hlast : Fin.last s ∈ d.boundaries.erase 0 :=
      mem_erase.mpr ⟨fun h => by have hh := congrArg Fin.val h; simp [hs.ne'] at hh,
        d.getLast_mem⟩
    have he' := congrArg Finset.card he
    rw [card_map, card_erase_of_mem hlast, card_erase_of_mem d.zero_mem,
      d.card_boundaries_eq_succ_length, Composition.toCompositionAsSet_length] at he'
    have hc := c.length_pos_iff.mpr hs
    omega
  have hcount : ((univ : Finset (Fin (s - 1))).powersetCard (r - 1)).card =
      (s - 1).choose (r - 1) := by rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [← hcount]
  apply card_bij (fun c _ => e c)
  · intro c hc
    simp only [mem_powersetCard, subset_univ, true_and]
    have := (mem_filter.mp hc).2
    have := hcard c
    omega
  · intro a _ b _ h
    exact e.injective h
  · intro S hS
    refine ⟨e.symm S, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.apply_symm_apply S⟩
    have h := hcard (e.symm S)
    rw [e.apply_symm_apply] at h
    have := (mem_powersetCard.mp hS).2
    omega

private def peakAt (l : List ℕ) (i : ℕ) : ℕ :=
  match l.drop i with
  | a :: b :: c :: _ => if a = c then b - a else 0
  | _ => 0

private def peakKey (l : List ℕ) (i : ℕ) : ℕ × ℕ :=
  match l.drop i with
  | a :: b :: _ :: _ => (b, a)
  | _ => (0, 0)

private theorem peakAt_pos_iff {l : List ℕ} {i m b : ℕ} (hb : b < m) :
    (0 < peakAt l i ∧ peakKey l i = (m, b)) ↔ (l.drop i).take 3 = [b, m, b] := by
  rcases he : l.drop i with _ | ⟨a, _ | ⟨v, _ | ⟨z, t⟩⟩⟩ <;>
    simp [peakAt, peakKey, he, Nat.sub_pos_iff_lt, apply_ite]
  grind

private theorem expand_marked {l : List ℕ} {i m b : ℕ}
    (h : (l.drop i).take 3 = [b, m, b]) :
    l.take i ++ [b, m, b] ++ (l.drop i).drop 3 = l := by
  rw [List.append_assoc, ← h, List.take_append_drop, List.take_append_drop]

open Finset in
private theorem marked_card (n k i m b : ℕ) (hi : i ≤ k - 3) (hk : 3 < k)
    (hb : 0 < b) (hm : 0 < m) (hn : 2 * b + m ≤ n) :
    (univ.filter (fun c : Composition n => c.length = k ∧
      (c.blocks.drop i).take 3 = [b, m, b])).card =
    (univ.filter (fun d : Composition (n - 2 * b - m) => d.length = k - 3)).card := by
  let remove (c : Composition n) (h : (c.blocks.drop i).take 3 = [b, m, b]) :
      Composition (n - 2 * b - m) :=
    ⟨c.blocks.take i ++ (c.blocks.drop i).drop 3, fun {j} hj => by
      apply c.blocks_pos
      rw [← expand_marked h]
      simp only [List.mem_append] at hj ⊢
      tauto, by
      have hc := congrArg List.sum (expand_marked h)
      simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, c.blocks_sum] at hc ⊢
      omega⟩
  let insert (d : Composition (n - 2 * b - m)) : Composition n :=
    ⟨d.blocks.take i ++ [b, m, b] ++ d.blocks.drop i, fun {j} hj => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with (hj | rfl | rfl | rfl) | hj
      · exact d.blocks_pos (List.mem_of_mem_take hj)
      · exact hb
      · exact hm
      · exact hb
      · exact d.blocks_pos (List.mem_of_mem_drop hj), by
      have hd := congrArg List.sum (List.take_append_drop i d.blocks)
      simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, d.blocks_sum] at hd ⊢
      omega⟩
  have hins (d : Composition (n - 2 * b - m)) (hd : d.length = k - 3) :
      (insert d).blocks.drop i = [b, m, b] ++ d.blocks.drop i := by
    have hp : (d.blocks.take i).length = i := by simp [List.length_take, d.blocks_length, hd, hi]
    simp only [insert, List.append_assoc, List.drop_left' hp]
  refine card_bij' (fun c hc => remove c (mem_filter.mp hc).2.2) (fun d _ => insert d) ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨hl, hm⟩ := (mem_filter.mp hc).2
    have hc' := congrArg List.length (expand_marked hm)
    simp only [List.length_append, List.length_cons, List.length_nil, c.blocks_length, hl] at hc'
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← Composition.blocks_length]
    simp only [remove, List.length_append]
    omega
  · intro d hd
    have hd' := (mem_filter.mp hd).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rw [← Composition.blocks_length]
      have h := congrArg List.length (List.take_append_drop i d.blocks)
      simp only [List.length_append, d.blocks_length, hd'] at h
      simp only [insert, List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [hins d hd']
      rfl
  · intro c hc
    obtain ⟨hc', hmark⟩ := (mem_filter.mp hc).2
    have hp : (c.blocks.take i).length = i := by
      rw [List.length_take, c.blocks_length, hc', min_eq_left (by omega)]
    apply Composition.ext
    simp only [remove, insert, List.take_left' hp, List.drop_left' hp]
    exact expand_marked hmark
  · intro d hd
    have hd' := (mem_filter.mp hd).2
    have hp : (d.blocks.take i).length = i := by simp [List.length_take, d.blocks_length, hd', hi]
    apply Composition.ext
    simp only [remove, insert, List.append_assoc, List.take_left' hp, List.drop_left' hp]
    exact List.take_append_drop i d.blocks

open Finset in
private theorem marked_bounds {n k i m b : ℕ} (c : Composition n) (hl : c.length = k)
    (h : (c.blocks.drop i).take 3 = [b, m, b]) :
    0 < b ∧ 2 * b + m + (k - 3) ≤ n := by
  let r := c.blocks.take i ++ (c.blocks.drop i).drop 3
  have hsub : ∀ j ∈ r, 1 ≤ j := by
    intro j hj
    apply c.one_le_blocks
    rw [← expand_marked h]
    simp only [r, List.mem_append] at hj ⊢
    tauto
  have hb : 0 < b := c.blocks_pos (by rw [← expand_marked h]; simp)
  have hlength : r.length + 3 = k := by
    have H := congrArg List.length (expand_marked h)
    simp only [List.length_append, List.length_cons, List.length_nil, c.blocks_length, hl] at H
    simp only [r, List.length_append]
    omega
  have hsum : r.sum + (2 * b + m) = n := by
    have H := congrArg List.sum (expand_marked h)
    simp only [List.sum_append, List.sum_cons, List.sum_nil, c.blocks_sum] at H
    simp only [r, List.sum_append]
    omega
  exact ⟨hb, by have := List.length_le_sum_of_one_le r hsub; omega⟩

open Finset in
private theorem sum_peakAt (n k i : ℕ) (hi : i < k - 2) (hk : 3 < k) :
    ∑ c ∈ univ.filter (fun c : Composition n => c.length = k), peakAt c.blocks i =
      ∑ m ∈ Icc 2 (n - k + 1),
        ∑ b ∈ Icc 1 (min (m - 1) ((n - m - k + 3) / 2)),
          (n - 2 * b - m - 1).choose (k - 4) * (m - b) := by
  let mids := Icc 2 (n - k + 1)
  let bases (m : ℕ) := Icc 1 (min (m - 1) ((n - m - k + 3) / 2))
  let cs := univ.filter (fun c : Composition n => c.length = k)
  let w (c : Composition n) := peakAt c.blocks i
  let s := cs.filter (fun c => w c ≠ 0)
  let key (c : Composition n) : Σ _ : ℕ, ℕ :=
    ⟨(peakKey c.blocks i).1, (peakKey c.blocks i).2⟩
  have hmap : ∀ c ∈ s, key c ∈ mids.sigma bases := by
    intro c hc
    have hl := (mem_filter.mp (mem_filter.mp hc).1).2
    have hw := (mem_filter.mp hc).2
    rcases he : c.blocks.drop i with _ | ⟨a, _ | ⟨m, _ | ⟨b, t⟩⟩⟩
    · exact (hw (by simp [w, peakAt, he])).elim
    · exact (hw (by simp [w, peakAt, he])).elim
    · exact (hw (by simp [w, peakAt, he])).elim
    have hpos : (if a = b then m - a else 0) ≠ 0 := by
      simpa only [w, peakAt, he] using hw
    have hab : a = b := by
      by_contra h
      apply hpos
      simp [h]
    subst b
    have hne : m - a ≠ 0 := by simpa using hpos
    have ham : a < m := Nat.sub_pos_iff_lt.mp (Nat.pos_of_ne_zero hne)
    have ⟨ha, H⟩ := marked_bounds c hl (show (c.blocks.drop i).take 3 = [a, m, a] by rw [he]; rfl)
    simp only [key, peakKey, he, mem_sigma, mids, bases, mem_Icc, le_min_iff]
    omega
  calc
    ∑ c ∈ cs, w c = ∑ c ∈ s, w c := (sum_filter_ne_zero cs).symm
    _ = ∑ p ∈ mids.sigma bases, ∑ c ∈ s.filter (fun c => key c = p), w c :=
      (sum_fiberwise_of_maps_to hmap w).symm
    _ = _ := by
      rw [sum_sigma]
      refine sum_congr rfl fun m hm => sum_congr rfl fun b hb => ?_
      have hm' := mem_Icc.mp hm
      have hb' := mem_Icc.mp hb
      have hbm : b < m := by omega
      let fiber := s.filter (fun c => key c = ⟨m, b⟩)
      have hF : fiber = univ.filter (fun c : Composition n => c.length = k ∧
          (c.blocks.drop i).take 3 = [b, m, b]) := by
        ext c
        simp only [fiber, s, cs, w, mem_filter, mem_univ, true_and, key, Sigma.mk.inj_iff,
          heq_eq_eq, ← Nat.pos_iff_ne_zero, and_assoc]
        have heq : (peakKey c.blocks i).1 = m ∧ (peakKey c.blocks i).2 = b ↔
            peakKey c.blocks i = (m, b) :=
          ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
        rw [heq, peakAt_pos_iff hbm]
      have hconst : ∀ c ∈ fiber, w c = m - b := by
        intro c hc
        have h := (mem_filter.mp (hF ▸ hc)).2.2
        have he : c.blocks.drop i = [b, m, b] ++ (c.blocks.drop i).drop 3 := by
          rw [← h, List.take_append_drop]
        change peakAt c.blocks i = _
        unfold peakAt
        rw [he]
        simp
      change ∑ c ∈ fiber, w c = _
      rw [sum_eq_card_nsmul hconst, hF, marked_card n k i m b (by omega) hk hb'.1 (by omega)
        (by omega), compositionFixedLength_card _ _ (by omega) (by omega), nsmul_eq_mul]
      congr 1

open Finset in
/-- **Total symmetric peak height over compositions with a fixed number of parts.** For
$n, k \ge 0$ let $\mathrm{hsp}(n, k)$ be the sum, over all compositions $c$ of $n$ with exactly
$k$ parts, of the symmetric peak height sum of the sequence of parts of $c$. If $k > 3$, then
for every $n \ge 0$
$$
\mathrm{hsp}(n, k) = (k - 2) \sum_{m=2}^{n-k+1} \sum_{b=1}^{\min(m-1,\, t_m)}
\binom{n - 2b - m - 1}{k - 4} (m - b),
\qquad t_m = \left\lfloor \frac{n - m - k + 3}{2} \right\rfloor,
$$
where an empty sum is $0$.

Source: Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of
Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65,
Theorem 2(a) (`integers-2026-A65-thm-2`). -/
theorem symmetricPeakHeightSum_compositions_length (n k : ℕ) (hk : 3 < k) :
    ∑ c ∈ Finset.univ.filter (fun c : Composition n => c.length = k),
        symmetricPeakHeightSum c.blocks =
      (k - 2) * ∑ m ∈ Finset.Icc 2 (n - k + 1),
        ∑ b ∈ Finset.Icc 1 (min (m - 1) ((n - m - k + 3) / 2)),
          (n - 2 * b - m - 1).choose (k - 4) * (m - b) := by
  calc
    _ = ∑ c ∈ (univ.filter fun c : Composition n => c.length = k),
           ∑ i ∈ range (k - 2), peakAt c.blocks i := by
      refine sum_congr rfl fun c hc => ?_
      rw [symmetricPeakHeightSum_eq_sum_drop, c.blocks_length, (mem_filter.mp hc).2]
      rfl
    _ = ∑ i ∈ range (k - 2),
          ∑ c ∈ (univ.filter fun c : Composition n => c.length = k), peakAt c.blocks i := sum_comm
    _ = _ := by
      trans ∑ _i ∈ range (k - 2),
        ∑ m ∈ Icc 2 (n - k + 1),
          ∑ b ∈ Icc 1 (min (m - 1) ((n - m - k + 3) / 2)),
            (n - 2 * b - m - 1).choose (k - 4) * (m - b)
      · exact sum_congr rfl fun i hi => sum_peakAt n k i (mem_range.mp hi) hk
      · simp

end

end MetaMathlibExt
