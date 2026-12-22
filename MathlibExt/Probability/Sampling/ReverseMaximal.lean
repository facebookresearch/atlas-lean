/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Sampling.SimpleRandomSampling
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Data.List.Permutation
public import Mathlib.Probability.UniformOn
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximal deviations of the running sample mean without replacement

Read a uniform ordering of the labels backwards. Given the retained labels and the revealed
suffix, the next deletion is uniform on the retained set. The mean of the remaining sample
is therefore a reverse martingale. We count the first threshold crossing seen in this reverse
scan, rather than adding a probability for each possible sample size.
-/

noncomputable section

namespace MathlibExt.Probability.Sampling

open MathlibExt.Probability.Causality Finset
open scoped Nat

variable {ι : Type*}

/-- **All labelled sample orders.** Each permutation of the population labels occurs once;
labels with equal measured values are not merged. A uniform draw from this finite set is
the entire sampling-without-replacement path, not a new independent subset at each size.

Source: R. Bardenet and O.-A. Maillard, *Concentration inequalities for sampling without
replacement*, [§2, Lemma 2.1 and its proof, pp. 5–6](https://arxiv.org/pdf/1309.4029v2#page=6). -/
@[expose] public def sampleOrders (s : Finset ι) : Finset (List ι) := by
  classical exact s.toList.permutations.toFinset

private lemma mem_orders [DecidableEq ι] {s : Finset ι} {l : List ι} :
    l ∈ sampleOrders s ↔ l.Nodup ∧ l.toFinset = s := by
  simp only [sampleOrders, List.mem_toFinset, List.mem_permutations]; constructor
  · intro h; exact ⟨h.nodup_iff.mpr s.nodup_toList,
      (List.toFinset_eq_of_perm _ _ h).trans s.toList_toFinset⟩
  · rintro ⟨nd, e⟩; exact List.perm_of_nodup_nodup_toFinset_eq nd s.nodup_toList
      (e.trans s.toList_toFinset.symm)
private lemma len {s : Finset ι} {l : List ι} (h : l ∈ sampleOrders s) : l.length = s.card := by
  classical
  obtain ⟨nd, e⟩ := mem_orders.mp h; rw [← List.toFinset_card_of_nodup nd, e]
private lemma orders_card (s : Finset ι) : (sampleOrders s).card = s.card.factorial := by
  classical
  rw [sampleOrders, List.toFinset_card_of_nodup (List.nodup_permutations _ s.nodup_toList),
    List.length_permutations, Finset.length_toList]

private lemma snoc_mem [DecidableEq ι] {s : Finset ι} {a : ι} {l : List ι} :
    l ++ [a] ∈ sampleOrders s ↔ a ∈ s ∧ l ∈ sampleOrders (s.erase a) := by
  rw [mem_orders, mem_orders, List.nodup_append']
  simp only [List.nodup_singleton, true_and, List.toFinset_append, List.toFinset_cons,
    List.toFinset_nil, insert_empty_eq]
  constructor
  · rintro ⟨⟨hl, hd⟩, rfl⟩
    have no : a ∉ l.toFinset := by intro h; exact hd (List.mem_toFinset.mp h) (by simp)
    exact ⟨by simp, hl, by ext x; by_cases e : x = a <;> simp_all⟩
  · rintro ⟨ha, hl, eq⟩
    have no : a ∉ l := by
      intro h; have H := List.mem_toFinset.mpr h; rw [eq] at H
      exact notMem_erase _ _ H
    refine ⟨⟨hl, ?_⟩, by rw [eq]; ext x; by_cases e : x = a <;> simp_all⟩
    intro x hx h
    have e : x = a := by simpa using h
    exact no (e ▸ hx)

private lemma sum_snoc [DecidableEq ι] (s : Finset ι) (pos : 0 < s.card) (g : List ι → ℝ) :
    ∑ l ∈ sampleOrders s, g l = ∑ i ∈ s, ∑ u ∈ sampleOrders (s.erase i), g (u ++ [i]) := by
  classical
  rw [Finset.sum_sigma']; symm
  apply Finset.sum_bij (fun x _ ↦ x.2 ++ [x.1])
  · intro x hx; exact snoc_mem.mpr (Finset.mem_sigma.mp hx)
  · intro x hx y hy e; obtain ⟨i, l⟩ := x; obtain ⟨j, u⟩ := y
    change l ++ [i] = u ++ [j] at e; have last := congrArg List.getLast? e
    have h : i = j := by simpa using last
    subst j; have h' : l = u := List.append_cancel_right e; subst u; rfl
  · intro l hl; rcases List.eq_nil_or_concat' l with rfl | ⟨u, i, rfl⟩
    · have H := len hl; simp at H; omega
    · exact ⟨⟨i, u⟩, Finset.mem_sigma.mpr (snoc_mem.mp hl), rfl⟩
  · intros; rfl

private lemma erase_layer [DecidableEq ι] (s : Finset ι) (n : ℕ) (g : Finset ι → ℝ) :
    ∑ i ∈ s, ∑ t ∈ (s.erase i).powersetCard n, g t =
      ((s.card - n : ℕ) : ℝ) * ∑ t ∈ s.powersetCard n, g t := by
  classical
  have eq i : (s.erase i).powersetCard n = (s.powersetCard n).filter (fun t ↦ i ∉ t) := by
    ext t; simp only [mem_powersetCard, subset_erase, mem_filter]; tauto
  simp_rw [eq, sum_filter]; rw [sum_comm, mul_sum]; apply sum_congr rfl; intro t ht
  rw [← sum_filter, ← sdiff_eq_filter, sum_const, nsmul_eq_mul,
    card_sdiff_of_subset (mem_powersetCard.mp ht).1, (mem_powersetCard.mp ht).2]

private lemma prefix_sum [DecidableEq ι] (s : Finset ι) (n : ℕ) (le : n ≤ s.card)
    (g : Finset ι → ℝ) :
    ∑ l ∈ sampleOrders s, g (l.take n).toFinset =
      (n.factorial : ℝ) * (s.card - n).factorial * ∑ t ∈ s.powersetCard n, g t := by
  classical
  generalize diff : s.card - n = m
  induction m generalizing s with
  | zero =>
    have eq : n = s.card := by omega
    have f l (hl : l ∈ sampleOrders s) : g (l.take n).toFinset = g s := by
      rw [List.take_of_length_le (by rw [len hl, ← eq]), (mem_orders.mp hl).2]
    rw [eq, powersetCard_self, sum_singleton, ← eq, sum_congr rfl f, sum_const,
      nsmul_eq_mul, orders_card, ← eq]; simp
  | succ m ih =>
    have big : 0 < s.card := by omega
    have card i (hi : i ∈ s) : (s.erase i).card = n + m := by rw [card_erase_of_mem hi]; omega
    rw [sum_snoc s big]
    have term i (hi : i ∈ s) : (∑ u ∈ sampleOrders (s.erase i), g ((u ++ [i]).take n).toFinset) =
        (n.factorial : ℝ) * m.factorial * ∑ t ∈ (s.erase i).powersetCard n, g t := by
      have f u (hu : u ∈ sampleOrders (s.erase i)) : (u ++ [i]).take n = u.take n :=
        List.take_append_of_le_length (by rw [len hu, card i hi]; omega)
      rw [sum_congr rfl (fun u hu ↦ congrArg (fun v : List ι ↦ g v.toFinset) (f u hu))]
      exact ih _ (by rw [card i hi];omega) (by rw [card i hi];omega)
    rw [sum_congr rfl term, ← mul_sum, erase_layer, diff, Nat.factorial_succ]; push_cast; ring

/-- **Reverse one-step mean identity.** When $j\ge2$ labels remain, uniformly deleting one
of them leaves the current sample mean unchanged in expectation. The statement holds on
every retained set, not just under the initial distribution of sets.

Source: Bardenet and Maillard,
[§2, Lemma 2.1, (4), pp. 5–6](https://arxiv.org/pdf/1309.4029v2#page=6),
with the population mean added back. -/
public theorem erase_mean [DecidableEq ι] (s : Finset ι) (y : ι → ℝ) (size : 2 ≤ s.card) :
    (∑ i ∈ s, sampleMean y (s.erase i)) / s.card = sampleMean y s := by
  have pos : (0 : ℝ) < s.card := by exact_mod_cast (by omega : 0 < s.card)
  have den : (0 : ℝ) < (s.card - 1 : ℕ) := by exact_mod_cast (by omega : 0 < s.card - 1)
  have eq i (hi : i ∈ s) : sampleMean y (s.erase i) =
      ((∑ j ∈ s, y j) - y i) / (s.card - 1 : ℕ) := by
    rw [sampleMean, card_erase_of_mem hi, ← sum_erase_add s y hi]; ring
  rw [sum_congr rfl eq, ← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul, sampleMean,
    Nat.cast_sub (by omega : 1 ≤ s.card), Nat.cast_one] at *
  field_simp

private lemma delete_jensen [DecidableEq ι] (s : Finset ι) (y : ι → ℝ) (f : ℝ → ℝ)
    (conv : ConvexOn ℝ Set.univ f) (size : 2 ≤ s.card) :
    s.card * f (sampleMean y s) ≤ ∑ i ∈ s, f (sampleMean y (s.erase i)) := by
  let w (_ : ι) := (s.card : ℝ)⁻¹
  have pos : (0 : ℝ) < s.card := by exact_mod_cast (by omega : 0 < s.card)
  have sum1 : ∑ i ∈ s, w i = 1 := by simp [w, pos.ne']
  have J := conv.map_sum_le (t := s) (w := w) (p := fun i ↦ sampleMean y (s.erase i))
    (fun _ _ ↦ inv_nonneg.mpr pos.le) sum1 (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, w, ← mul_sum] at J
  rw [← div_eq_inv_mul, erase_mean s y size, ← div_eq_inv_mul] at J
  simpa only [mul_comm] using (le_div_iff₀ pos).mp J

private abbrev atSize [DecidableEq ι] (n : ℕ) (l : List ι) := (l.take n).toFinset
private def crossed [DecidableEq ι] (n : ℕ) (F : Finset ι → ℝ) (b : ℝ) (l : List ι) : Prop :=
  ∃ j ∈ Icc n l.length, b ≤ F (atSize j l)

/-- **Orders with a threshold crossing.** On a single ordering of $N$ labels, inspect the
prefix sets of sizes $n,n+1,\ldots,N$. Count the order once if any inspected statistic meets
or exceeds $b$, regardless of how many crossings occur. The statistic need not be monotone.

Source: the reverse sampling order in Bardenet and Maillard,
[§2, Lemma 2.1 and Theorem 2.4, pp. 5–6, 9](https://arxiv.org/pdf/1309.4029v2#page=6);
the finite path event is defined here for a general statistic. -/
@[expose] public def crossingOrders [DecidableEq ι] (s : Finset ι) (n : ℕ)
    (F : Finset ι → ℝ) (b : ℝ) : Finset (List ι) := by
  classical exact (sampleOrders s).filter fun l ↦ ∃ j ∈ Icc n l.length, b ≤ F (l.take j).toFinset

private lemma full {s : Finset ι} [DecidableEq ι] {l : List ι} (hl : l ∈ sampleOrders s) :
    atSize s.card l = s := by
  rw [atSize, List.take_of_length_le (len hl).le, (mem_orders.mp hl).2]
private lemma shorten [DecidableEq ι] {n : ℕ} {u : List ι} {a : ι} (h : n ≤ u.length) :
    atSize n (u ++ [a]) = atSize n u := by rw [atSize, List.take_append_of_le_length h]
private lemma cross_snoc [DecidableEq ι] (n : ℕ) (F : Finset ι → ℝ) (b : ℝ) {s : Finset ι}
    {a : ι} {u : List ι} (ha : a ∈ s) (hu : u ∈ sampleOrders (s.erase a)) (le : n ≤ s.card) :
    crossed n F b (u ++ [a]) ↔ b ≤ F s ∨ crossed n F b u := by
  have parent := snoc_mem.mpr ⟨ha, hu⟩; have length := len parent
  constructor
  · rintro ⟨j, hj, hit⟩; obtain ⟨nj, jn⟩ := mem_Icc.mp hj
    rcases jn.lt_or_eq with lt | rfl
    · have ok : j ≤ u.length := by simpa using lt
      exact Or.inr ⟨j, mem_Icc.mpr ⟨nj, ok⟩, shorten ok ▸ hit⟩
    · exact Or.inl (by simpa only [length, full parent] using hit)
  · rintro (hit| ⟨j, hj, hit⟩)
    · exact ⟨s.card, mem_Icc.mpr ⟨le, length.ge⟩, by rwa [full parent]⟩
    · obtain ⟨nj, ju⟩ := mem_Icc.mp hj
      exact ⟨j, mem_Icc.mpr ⟨nj, by simp; omega⟩, by rwa [shorten ju]⟩

private lemma path_estimate [DecidableEq ι] (n : ℕ) (F : Finset ι → ℝ) (b : ℝ)
    (s : Finset ι)
    (subm : ∀ t : Finset ι, t ⊆ s → n < t.card → t.card * F t ≤ ∑ i ∈ t, F (t.erase i))
    (le : n ≤ s.card) :
    ((sampleOrders s).card : ℝ) * F s ≤ ∑ l ∈ sampleOrders s, F (atSize n l) ∧
    0 ≤ ∑ l ∈ crossingOrders s n F b, (F (atSize n l) - b) := by
  classical
  let loss (l : List ι) := F (atSize n l)
  let gain (l : List ι) := if crossed n F b l then loss l - b else 0
  have rep (t : Finset ι) : (∑ l ∈ crossingOrders t n F b, (F (atSize n l) - b)) =
      ∑ l ∈ sampleOrders t, gain l := by
    unfold crossingOrders gain crossed loss atSize; rw [sum_filter]
    apply sum_congr rfl; intro l _; split_ifs <;> rfl
  simp only [rep]; change _ ≤ ∑ l ∈ sampleOrders s, loss l ∧ _
  generalize diff : s.card - n = m
  induction m generalizing s with
  | zero =>
    have eq : n = s.card := by omega
    have endpt l (hl : l ∈ sampleOrders s) : loss l = F s := by dsimp [loss]; rw [eq, full hl]
    refine ⟨le_of_eq (by rw [sum_congr rfl endpt, sum_const, nsmul_eq_mul]), sum_nonneg ?_⟩
    intro l hl; unfold gain; split_ifs with hit
    · obtain ⟨j, hj, hb⟩ := hit; have h := mem_Icc.mp hj; have L := len hl
      have e : j = n := by omega
      subst j; exact sub_nonneg.mpr hb
    · exact le_rfl
  | succ m ih =>
    have big : n < s.card := by omega
    have card i (hi : i ∈ s) : (s.erase i).card = n + m := by rw [card_erase_of_mem hi]; omega
    have step i (hi : i ∈ s) := ih (s.erase i) (fun t sub ↦ subm t (sub.trans (erase_subset _ _)))
      (by rw [card i hi]; omega) (by rw [card i hi]; omega)
    have endpt i (hi : i ∈ s) (u : List ι) (hu : u ∈ sampleOrders (s.erase i)) :
        loss (u ++ [i]) = loss u := by
      exact congrArg F (shorten (by rw [len hu, card i hi];omega))
    have M : ((sampleOrders s).card : ℝ) * F s ≤ ∑ l ∈ sampleOrders s, loss l := by
      rw [sum_snoc s (by omega)]
      have small i (hi : i ∈ s) : ((n + m).factorial : ℝ) * F (s.erase i) ≤
          ∑ l ∈ sampleOrders (s.erase i), loss (l ++ [i]) := by
        rw [sum_congr rfl (endpt i hi)]; simpa only [orders_card, card i hi] using (step i hi).1
      refine le_trans ?_ (sum_le_sum small); rw [← mul_sum, orders_card]
      have eq : s.card = (n + m) + 1 := by omega
      have h := mul_le_mul_of_nonneg_left (subm s Subset.rfl big)
        (Nat.cast_nonneg (α := ℝ) (n + m).factorial)
      simpa only [eq, Nat.factorial_succ, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using h
    refine ⟨M, ?_⟩; by_cases hit : b ≤ F s
    · have e l (hl : l ∈ sampleOrders s) : gain l = loss l - b := by
        apply ite_eq_left; exact ⟨s.card, mem_Icc.mpr ⟨le, (len hl).ge⟩, by rwa [full hl]⟩
      rw [sum_congr rfl e, sum_sub_distrib, sum_const, nsmul_eq_mul]
      exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hit (Nat.cast_nonneg _)).trans M)
    · rw [sum_snoc s (by omega)]; apply sum_nonneg; intro i hi
      have e l (hl : l ∈ sampleOrders (s.erase i)) : gain (l ++ [i]) = gain l := by
        unfold gain; simp only [cross_snoc n F b hi hl le, hit, false_or, endpt i hi l hl]
      rw [sum_congr rfl e]; exact (step i hi).2

/-- **Reverse-scan threshold inequality, localized to crossing paths.** Let $F$ be a
statistic whose mean after a uniform deletion is at least its present value on all sets
larger than $n$. Among orderings which cross $b$ at any sample size from $n$ to the census,
the sum of the terminal values $F(S_n)$ is at least $b$ times the number of such orderings.
The statistic may be signed; the sum on the right is only over crossing paths.
A signed statistic cannot in general replace that sum by the sum over all paths.

Source: proved here by first crossing in the reverse scan, using the sampling structure of
Bardenet and Maillard, [§2, Lemma 2.1, pp. 5–6](https://arxiv.org/pdf/1309.4029v2#page=6). -/
public theorem crossing_charge [DecidableEq ι] (s : Finset ι) {n : ℕ} (le : n ≤ s.card)
    (F : Finset ι → ℝ) (b : ℝ)
    (subm : ∀ t : Finset ι, t ⊆ s → n < t.card → t.card * F t ≤ ∑ i ∈ t, F (t.erase i)) :
    b * (crossingOrders s n F b).card ≤ ∑ l ∈ crossingOrders s n F b, F (l.take n).toFinset := by
  have h := (path_estimate n F b s subm le).2
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm _ b, sub_nonneg] at h; exact h

/-- **Maximal inequality for a nonnegative convex loss of the sample mean.** Let
$1\le n\le N$. On one uniform ordering of $N$ labels, the probability of a loss at least
$b>0$ at any size from $n$ through $N$ is at most the size-$n$ expected loss divided by $b$.
Nonnegativity permits including the paths that never cross in that expectation.

Source: the maximal consequence is proved here from Bardenet and Maillard,
[§2, Lemma 2.1, (4), pp. 5–6](https://arxiv.org/pdf/1309.4029v2#page=6), using convexity
after a reverse deletion. This is not their fixed-size range-exponential bound. -/
public theorem convex_running_maximal [Fintype ι] [DecidableEq ι] (y : ι → ℝ) (f : ℝ → ℝ)
    (conv : ConvexOn ℝ Set.univ f) (nn : ∀ z, 0 ≤ f z) {n : ℕ} (hn : 1 ≤ n)
    (le : n ≤ Fintype.card ι) {b : ℝ} (hb : 0 < b) :
    ((crossingOrders univ n (fun S ↦ f (sampleMean y S)) b).card : ℝ) / (Fintype.card ι).factorial ≤
      randExp n (fun S ↦ f (sampleMean y S)) / b := by
  classical
  let F (t : Finset ι) := f (sampleMean y t)
  let s := (univ : Finset ι)
  have h := crossing_charge s (show n ≤ s.card by simpa [s] using le) F b
    (fun t _ h ↦ delete_jensen t y f conv (by omega))
  have H := h.trans (sum_le_sum_of_subset_of_nonneg (show crossingOrders s n F b ⊆ sampleOrders s by
    exact filter_subset ..) (fun l _ _ ↦ nn _))
  change b * (crossingOrders s n F b).card ≤ ∑ l ∈ sampleOrders s, F (atSize n l) at H
  rw [prefix_sum s n (by simpa [s] using le) F] at H
  have card : s.card = Fintype.card ι := card_univ
  have bin : ((Fintype.card ι).choose n : ℝ) * n.factorial * (Fintype.card ι - n).factorial =
      (Fintype.card ι).factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
  have ch : (0 : ℝ) < (Fintype.card ι).choose n := Nat.cast_pos.mpr (Nat.choose_pos le)
  change ((crossingOrders s n F b).card : ℝ) / (Fintype.card ι).factorial ≤
    ((∑ t ∈ s.powersetCard n, F t) / (Fintype.card ι).choose n) / b
  rw [card] at H; rw [← bin]; field_simp
  nlinarith only [H, mul_le_mul_of_nonneg_left H ch.le]

private lemma square_convex (c : ℝ) : ConvexOn ℝ Set.univ (fun x : ℝ ↦ (x - c) ^ 2) := by
  simpa [Function.comp_def, sub_eq_add_neg] using
    (even_two.convexOn_pow (𝕜 := ℝ)).comp_affineMap (AffineEquiv.vaddConst ℝ (-c)).toAffineMap

/-- **Variance bound for the maximum absolute running error.** Suppose $1\le n\le N$ and
$\varepsilon>0$. The probability that any sample mean from size $n$ through $N$ differs
from the population mean by at least $\varepsilon$ is at most
$(1-n/N)S^2/(n\varepsilon^2)$, where $S^2$ uses divisor $N-1$. At a census the bound is
zero, also for a one-label population. Repeated values at distinct labels are allowed.

Source: proved here using Bardenet and Maillard,
[§2, Lemma 2.1, pp. 5–6](https://arxiv.org/pdf/1309.4029v2#page=6) and the exact
simple-random-sampling variance `randExp_sq_sampleMean_sub_popMean`. -/
public theorem running_mean_deviation [Fintype ι] [DecidableEq ι] (y : ι → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (le : n ≤ Fintype.card ι) {ε : ℝ} (he : 0 < ε) :
    ((crossingOrders univ n (fun t ↦ |sampleMean y t - popMean y|) ε).card : ℝ) /
      (Fintype.card ι).factorial ≤
      (1 - (n : ℝ) / Fintype.card ι) * popVar y / (n * ε ^ 2) := by
  have H := convex_running_maximal y _ (square_convex (popMean y))
    (fun _ ↦ sq_nonneg _) hn le (sq_pos_of_pos he)
  have eq : crossingOrders univ n (fun t ↦ |sampleMean y t - popMean y|) ε =
      crossingOrders univ n (fun t ↦ (sampleMean y t - popMean y) ^ 2) (ε ^ 2) := by
    classical
    apply filter_congr; intro l _
    apply exists_congr; intro j; apply and_congr_right; intro _
    exact (sq_le_sq₀ he.le (abs_nonneg _)).symm.trans (by rw [sq_abs])
  rw [eq]; rw [randExp_sq_sampleMean_sub_popMean y hn le, div_div] at H; exact H

open MeasureTheory ProbabilityTheory

private lemma uniform_cross [DecidableEq ι] [MeasurableSpace (List ι)]
    [MeasurableSingletonClass (List ι)]
    (s : Finset ι) (n : ℕ) (F : Finset ι → ℝ) (b : ℝ) :
    (uniformOn (sampleOrders s : Set (List ι))).real {l | crossed n F b l} =
      ((crossingOrders s n F b).card : ℝ) / s.card.factorial := by
  classical
  have e : (sampleOrders s : Set (List ι)) ∩ {l | crossed n F b l} =
      (crossingOrders s n F b : Set (List ι)) := by
    ext; simp [crossingOrders, crossed, atSize]
  rw [measureReal_def, uniformOn, cond_apply (sampleOrders s).measurableSet, e,
    Measure.count_apply_finset, Measure.count_apply_finset,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    orders_card]; ring

/-- **A uniform path, not separately sampled marginals.** For a nonnegative convex loss and
$1\le n\le N$, the probability under one uniform ordering that the loss reaches $b>0$ at
some size from $n$ to the census is at most its fixed-size-$n$ expectation divided by $b$.

Source: probability form proved here from Bardenet and Maillard,
[§2, Lemma 2.1, (4), pp. 5–6](https://arxiv.org/pdf/1309.4029v2#page=6). -/
public theorem uniform_convex_crossing [Fintype ι] [DecidableEq ι] [MeasurableSpace (List ι)]
    [MeasurableSingletonClass (List ι)] (y : ι → ℝ) (f : ℝ → ℝ) (conv : ConvexOn ℝ Set.univ f)
    (nn : ∀ z, 0 ≤ f z) {n : ℕ} (hn : 1 ≤ n) (le : n ≤ Fintype.card ι) {b : ℝ} (hb : 0 < b) :
    (uniformOn (sampleOrders (univ : Finset ι) : Set (List ι))).real
      {l | ∃ j ∈ Icc n l.length, b ≤ f (sampleMean y (l.take j).toFinset)} ≤
      randExp n (fun t ↦ f (sampleMean y t)) / b := by
  change (uniformOn _).real {l | crossed n (fun t ↦ f (sampleMean y t)) b l} ≤ _
  rw [uniform_cross, card_univ]; exact convex_running_maximal y f conv nn hn le hb

private lemma shifted_square [Fintype ι] (y : ι → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (le : n ≤ Fintype.card ι) (a : ℝ) : randExp n (fun t ↦ (sampleMean y t - (popMean y - a)) ^ 2) =
      (1 - (n : ℝ) / Fintype.card ι) * popVar y / n + a ^ 2 := by
  classical
  have avg := randExp_sampleMean y hn le
  have var := randExp_sq_sampleMean_sub_popMean y hn le
  let S := (univ : Finset ι).powersetCard n
  let c := (Fintype.card ι).choose n
  have nz : (c : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos le)).ne'
  have card : S.card = c := by simp [S, c]
  change (∑ t ∈ S, sampleMean y t) / (c : ℝ) = _ at avg
  change (∑ t ∈ S, (sampleMean y t - popMean y) ^ 2) / (c : ℝ) = _ at var
  change (∑ t ∈ S, (sampleMean y t - (popMean y - a)) ^ 2) / (c : ℝ) = _
  have eq t : (sampleMean y t - (popMean y - a)) ^ 2 =
      (sampleMean y t - popMean y) ^ 2 + (2 * a * sampleMean y t + (a ^ 2 - 2 * a * popMean y)) :=
    by ring
  simp_rw [eq]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card, ← var]
  field_simp [nz] at avg ⊢; linear_combination 2 * a * avg

/-- **One-sided maximal variance inequality.** Put $V=(1-n/N)S^2/n$. The chance that
some running mean at size $j\ge n$ exceeds the population mean by at least $e>0$ is at
most $V/(V+e^2)$. This is the one-sided Cantelli improvement, also zero when $V=0$. It
uses no range bound and holds for the entire path on the same uniform ordering.

Source: proved here by optimizing the shifted square in the reverse-sampling argument
from Bardenet and Maillard, [§2, Lemma 2.1, pp. 5–6](https://arxiv.org/pdf/1309.4029v2#page=6),
using main's fixed-size mean and variance identities. -/
public theorem running_upper_cantelli [Fintype ι] [DecidableEq ι] (y : ι → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (le : n ≤ Fintype.card ι) {e : ℝ} (he : 0 < e) :
    let V := (1 - (n : ℝ) / Fintype.card ι) * popVar y / n
    ((crossingOrders univ n (fun t ↦ sampleMean y t - popMean y) e).card : ℝ) /
      (Fintype.card ι).factorial ≤ V / (V + e ^ 2) := by
  classical
  let V := (1 - (n : ℝ) / Fintype.card ι) * popVar y / n
  have v0 : 0 ≤ V := by
    change 0 ≤ (1 - (n : ℝ) / Fintype.card ι) * popVar y / n
    rw [← randExp_sq_sampleMean_sub_popMean y hn le]; unfold randExp; positivity
  let a := V / e; have a0 : 0 ≤ a := div_nonneg v0 he.le
  have b := sq_pos_of_pos (add_pos_of_pos_of_nonneg he a0)
  have H := convex_running_maximal y _ (square_convex (popMean y - a)) (fun _ ↦ sq_nonneg _) hn le b
  rw [shifted_square y hn le a] at H
  have sub : crossingOrders univ n (fun t ↦ sampleMean y t - popMean y) e ⊆
      crossingOrders univ n (fun t ↦ (sampleMean y t - (popMean y - a)) ^ 2) ((e + a) ^ 2) := by
    intro l h; obtain ⟨mem, j, ok, hit⟩ := mem_filter.mp h
    apply mem_filter.mpr; refine ⟨mem, j, ok, ?_⟩
    change (e + a) ^ 2 ≤ (sampleMean y _ - (popMean y - a)) ^ 2
    apply (sq_le_sq₀ (by linarith) (by linarith)).mpr; linarith
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (by positivity)).trans
    (H.trans_eq ?_)
  change (V + a ^ 2) / (e + a) ^ 2 = V / (V + e ^ 2)
  have pos : 0 < V + e ^ 2 := by positivity
  unfold a; field_simp; ring

end MathlibExt.Probability.Sampling
