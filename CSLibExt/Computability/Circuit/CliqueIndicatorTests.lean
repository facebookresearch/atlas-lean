/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Two finite graph experiments for a clique indicator

Probabilities are fractions of accepting seeds, not fractions of distinct graphs. Thus two
colourings that produce the same graph retain their separate probability mass.
-/

@[expose] public section

namespace Cslib.Circuit.CliqueTests

open Finset

private def partite {n q : ℕ} (c : Fin n → Fin q) : SimpleGraph (Fin n) where
  Adj x y := c x ≠ c y
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

private def planted {n : ℕ} (K : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ x ∈ K ∧ y ∈ K
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Acceptance under a uniform random colouring.**
On $n$ vertices choose uniformly among all maps to $q$ colours, with $q>0$ for a probability
experiment. Connect two vertices exactly when their colours differ. The acceptance probability
of the clique test on a fixed set $S$ is the fraction of maps for which $S$ spans a clique.
If there are no colouring maps the fraction is defined to be zero.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §13.3.1, Lemma 13.10, pp. 242–243,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The book compares a planted uniform $k$-vertex clique with a random $(k-1)$-colouring,
assuming sufficiently large $n$ and $k\le n^{1/4}$ for its dichotomy. The seed-count density
for arbitrary colour count $q$ and the zero convention for no seeds are defined here. -/
@[no_expose] noncomputable def colourProb {n : ℕ} (q : ℕ) (S : Finset (Fin n)) : ℝ := by
  classical
  exact (Fintype.card {c : Fin n → Fin q // (partite c).IsClique S} : ℝ) / q ^ n

/-- **Acceptance under a uniform planted clique.**
For $k\le n$, sample one of the $k$-element subsets $K$ of the $n$ vertices uniformly. Join
just the distinct pairs in $K$. The probability below counts those seeds for which a fixed
set $S$ is a clique, divided by the total number of seeds. The empty set and each singleton
are cliques, irrespective of the seed. For $k>n$ there are no seeds and the fraction is zero.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §13.3.1, Lemma 13.10, pp. 242–243,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The book compares a planted uniform $k$-vertex clique with a random $(k-1)$-colouring,
assuming sufficiently large $n$ and $k\le n^{1/4}$ for its dichotomy. The total mass-table
convention with no seeds when $k>n$ and its vacuous-clique cases are specified here. -/
@[no_expose] noncomputable def plantProb {n : ℕ} (k : ℕ) (S : Finset (Fin n)) : ℝ := by
  classical
  let seeds := (univ : Finset (Fin n)).powersetCard k
  exact ((seeds.filter fun K => (planted K).IsClique S).card : ℝ) / seeds.card

private def splitColours {n q : ℕ} (S : Finset (Fin n)) :
    {c : Fin n → Fin q // (partite c).IsClique S} ≃ (S ↪ Fin q) × (↥(univ \ S) → Fin q) where
  toFun c := (⟨fun x => c.val x, fun x y e => Subtype.ext <| by
    by_contra ne; exact (c.property x.property y.property ne) e⟩, fun x => c.val x)
  invFun p := ⟨fun x => if h : x ∈ S then p.1 ⟨x, h⟩ else p.2 ⟨x, by simpa using h⟩, by
    intro x hx y hy ne
    change (if h : x ∈ S then _ else _) ≠ (if h : y ∈ S then _ else _)
    change x ∈ S at hx
    change y ∈ S at hy
    simp only [hx, hy, ↓reduceDIte]; exact fun eq => ne (congrArg Subtype.val (p.1.injective eq))⟩
  left_inv c := by ext x; dsimp; split <;> rfl
  right_inv p := by
    apply Prod.ext
    · ext x; simp
    · funext x; simp [(mem_sdiff.mp x.property).2]

/-- **The colouring probability is a falling-factorial ratio.**
With $q>0$ equiprobable colours sampled independently at $n$ vertices and $s=|S|$, the
clique test accepts with probability $(q)_s/q^s$, where $(q)_s$ counts ordered selections
of $s$ distinct colours. It is zero for $s>q$ and one for $s=0,1$.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §13.3.1, Lemma 13.10, pp. 242–243,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The book compares a planted uniform $k$-vertex clique with a random $(k-1)$-colouring,
assuming sufficiently large $n$ and $k\le n^{1/4}$ for its dichotomy. The exact
falling-factorial ratio for any $q>0$ and all set sizes is proved here; the text uses a
birthday estimate. -/
theorem colourProb_eq {n q : ℕ} (hq : 0 < q) (S : Finset (Fin n)) :
    colourProb q S = (q.descFactorial S.card : ℝ) / (q : ℝ) ^ S.card := by
  classical
  have count := Fintype.card_congr (splitColours (q := q) S)
  simp only [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
    Fintype.card_fun] at count
  have H := card_sdiff_add_card_eq_card (subset_univ S)
  simp only [card_univ, Fintype.card_fin] at H
  unfold colourProb
  rw [count, Nat.cast_mul, Nat.cast_pow]
  have power : (q : ℝ)^n = (q : ℝ)^((univ \ S).card) * (q : ℝ)^S.card := by rw [← pow_add, H]
  rw [power]; field_simp

private theorem planted_iff {n} (K S : Finset (Fin n)) :
    (planted K).IsClique S ↔ S.card ≤ 1 ∨ S ⊆ K := by
  constructor
  · intro h
    by_cases small : S.card ≤ 1
    · exact Or.inl small
    · right; intro x hx
      have others : (S.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx]; omega)
      obtain ⟨y, hy⟩ := others
      exact (h hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm).2.1
  · rintro (h | h)
    · exact SimpleGraph.IsClique.of_subsingleton (Finset.card_le_one.mp h)
    · exact fun x hx y hy hxy => ⟨hxy, h hx, h hy⟩

/-- **The planted probability counts containing subsets, except for vacuous cliques.**
For $k\le n$ choose a uniform $k$-set on $n$ vertices and put all edges inside that set only.
For $s=|S|\le1$ the clique indicator is always true. For $2\le s\le k$ its probability is
$\binom{n-s}{k-s}/\binom nk$, and for $s>k$ with $s\ge2$ it is zero. Natural differences
$a-b$ denote $\max\{a-b,0\}$.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §13.3.1, Lemma 13.10, pp. 242–243,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The book compares a planted uniform $k$-vertex clique with a random $(k-1)$-colouring,
assuming sufficiently large $n$ and $k\le n^{1/4}$ for its dichotomy. The text uses a
containment ratio in the large-set case; the full piecewise count, including all empty and
singleton cases, is proved here. -/
theorem plantProb_eq {n k : ℕ} (hk : k ≤ n) (S : Finset (Fin n)) :
    plantProb k S = if S.card ≤ 1 then 1 else if S.card ≤ k then
      (((n - S.card).choose (k - S.card) : ℕ) : ℝ) / n.choose k else 0 := by
  classical
  unfold plantProb
  simp only [planted_iff, card_powersetCard, card_univ, Fintype.card_fin]
  by_cases small : S.card ≤ 1
  · simp [small, Nat.choose_pos hk |>.ne']
  · simp only [small, false_or, ite_false]
    split_ifs with hs
    · rw [card_filter_powersetCard_subset S univ k (subset_univ S) hs]; simp
    · have empty : ((univ.powersetCard k).filter (S ⊆ ·)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro K h
        obtain ⟨mem, sub⟩ := mem_filter.mp h
        have := card_le_card sub; have := (mem_powersetCard.mp mem).2; omega
      simp [empty]

private noncomputable def ratio (q s : ℕ) := (q.descFactorial s : ℝ) / (q : ℝ)^s
private theorem birthday {q : ℕ} (hq : 0 < q) (s : ℕ) (hs : s ≤ q) :
    1 - (s : ℝ) * (s - 1 : ℝ) / (2*q) ≤ ratio q s ∧ ratio q s ≤ 1 := by
  have qr : (0 : ℝ) < q := by exact_mod_cast hq
  induction s with
  | zero => simp [ratio]
  | succ s ih =>
    have hsq : s ≤ q := by omega
    obtain ⟨lb, ub⟩ := ih hsq
    have next : ratio q (s + 1) = (1 - (s : ℝ) / q) * ratio q s := by
      simp [ratio, Nat.descFactorial_succ, Nat.cast_sub hsq, pow_succ]; field_simp
    rw [next]
    have nonneg : 0 ≤ ratio q s := by unfold ratio; positivity
    push_cast
    constructor
    · have loss := mul_le_mul_of_nonneg_left ub (show 0 ≤ (s : ℝ) / q by positivity)
      field_simp at lb loss ⊢; nlinarith
    · exact (mul_le_of_le_one_left nonneg (by linarith [show (0 : ℝ) ≤ s/q by positivity])).trans ub

private theorem falling_bound {k n : ℕ} (hk : k ≤ n) (s : ℕ) (hs : s ≤ k) :
    k.descFactorial s * n^s ≤ n.descFactorial s * k^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hs' : s ≤ k := by omega
    have step : (k-s)*n ≤ (n-s)*k := by
      have m := Nat.mul_le_mul_left s hk
      zify [hs', hs'.trans hk] at *; nlinarith
    simpa only [Nat.descFactorial_succ, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      using Nat.mul_le_mul (ih hs') step

private theorem plant_bound {n k : ℕ} (hk : k ≤ n) (hn : 0 < n) (S : Finset (Fin n))
    (hs : 1 < S.card) : plantProb k S ≤ ((k : ℝ)/n)^S.card := by
  rw [plantProb_eq hk, ite_eq_right hs.not_ge]
  split_ifs with h
  · let s := S.card
    have comb := Nat.choose_mul (n := n) h
    have posN := Nat.choose_pos hk
    have posS := Nat.choose_pos (h.trans hk)
    have hh := falling_bound hk s h
    simp only [Nat.descFactorial_eq_factorial_mul_choose] at hh
    have hc : k.choose s * n^s ≤ n.choose s * k^s := by
      exact Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_assoc] using hh) (Nat.factorial_pos _)
    have cross := Nat.mul_le_mul_left (n.choose k) hc
    rw [← Nat.mul_assoc, comb] at cross
    have num : (n-s).choose (k-s) * n^s ≤ n.choose k * k^s :=
      Nat.le_of_mul_le_mul_left
        (by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using cross) posS
    rw [div_pow, div_le_div_iff₀ (by exact_mod_cast posN) (by positivity)]
    exact_mod_cast num.trans_eq (Nat.mul_comm ..)
  · positivity

/-- **One clique indicator separates poorly on the two uniform graph tests.**
Fix $2\le k$ and $k^2\le n$. For every fixed vertex set $S$, either a uniformly random
$(k-1)$-colouring makes $S$ a clique with probability at least $99/100$, or a uniformly chosen
planted $k$-clique makes it a clique with probability at most $n^{-\sqrt{k}/20}$. This also
applies to sets of size zero or one. In the colouring experiment
an edge joins distinct colours; in the planted experiment edges occur only within the seed.
Natural subtraction $k-1$ means $\max\{k-1,0\}$.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §13.3.1, Lemma 13.10, p. 243,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source assumes $k\le n^{1/4}$ and $n$ sufficiently large;
the version for every $n$ with $2\le k$ and $k^2\le n$ is proved here. -/
theorem indicator_dichotomy {n k : ℕ} (hk : 2 ≤ k) (hn : k ^ 2 ≤ n) (S : Finset (Fin n)) :
    99 / 100 ≤ colourProb (k - 1) S ∨ plantProb k S ≤ (n : ℝ) ^ (-Real.sqrt k / 20) := by
  let s := S.card
  let q := k - 1
  have hq : 0 < q := by dsimp [q]; omega
  have eqk : q + 1 = k := by dsimp [q]; omega
  have kn : k ≤ n := by nlinarith
  have nr : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  by_cases tiny : s ≤ 1
  · left; rw [colourProb_eq hq]; change 99/100 ≤ ratio q s
    interval_cases s <;>
      simp [ratio, Nat.descFactorial_succ, (by positivity : (q : ℝ) ≠ 0)] <;> norm_num
  by_cases small : 100 * s^2 ≤ k
  · left; rw [colourProb_eq hq]; change 99/100 ≤ ratio q s
    have hs : s ≤ q := by nlinarith [Nat.zero_le (s*(s-1))]
    apply le_trans _ (birthday hq s hs).1
    have sr : (100 : ℝ)*s^2 ≤ k := by exact_mod_cast small
    have qr : (q : ℝ) + 1 = k := by exact_mod_cast eqk
    rw [le_sub_comm, div_le_iff₀ (by positivity)]
    nlinarith
  · right
    have powBound := plant_bound kn (by omega) S (by omega)
    have root : (k : ℝ) ≤ Real.sqrt n :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hn)
    have rpos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
    have frac : (k : ℝ)/n ≤ (n : ℝ)^(-(1/2 : ℝ)) := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, div_le_iff₀ (by positivity)]
      calc (k : ℝ) ≤ Real.sqrt n := root
           _ = (Real.sqrt n)⁻¹ * n := by
             field_simp; nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)]
    have sqle : Real.sqrt k ≤ 10*s := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      exact_mod_cast (show k ≤ (10*s)^2 by nlinarith)
    calc plantProb k S ≤ ((k : ℝ)/n)^s := powBound
      _ ≤ ((n : ℝ)^(-(1/2 : ℝ)))^s := by gcongr
      _ = (n : ℝ)^(-(1/2 : ℝ) * s) := (Real.rpow_mul_natCast (by positivity) _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le nr (by linarith)

end Cslib.Circuit.CliqueTests
