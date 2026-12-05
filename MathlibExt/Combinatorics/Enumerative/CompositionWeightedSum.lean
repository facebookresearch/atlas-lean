/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Weighted sums over compositions

For a weight `w : ℕ → R` on part sizes, `compositionWeightedSum w n` is the sum, over the
compositions of `n`, of the product of the weights of the parts. Splitting off the first part
gives `compositionWeightedSum_succ`. When the weights satisfy a two-term linear recurrence from
the first index on, the sums satisfy a two-term recurrence too
(`compositionWeightedSum_recurrence`).

The proofs are those first written for real weights in
`MathlibExt.NumberTheory.PellPellLucasCompositionSumsSqrtTwo`, stated here for any commutative
semiring (commutative ring for the recurrence).
-/

namespace MetaMathlibExt

open Finset

@[expose] public section

variable {R : Type*}

/-- **Weighted sum over the compositions of $n$.** For a weight $w$ on part sizes with values in
a commutative semiring and a natural number $n$, the sum of $w(c_1) \cdots w(c_r)$ over all
compositions $(c_1, \dots, c_r)$ of $n$ (tuples of positive integers with
$c_1 + \dots + c_r = n$). -/
public def compositionWeightedSum [CommSemiring R] (w : ℕ → R) (n : ℕ) : R :=
  ∑ c : Composition n, (c.blocks.map w).prod

/-- **The weighted composition sum of $0$.** For every weight $w$, the weighted sum over the
compositions of $0$ is $1$: the only composition of $0$ is the empty one, whose product is $1$. -/
public theorem compositionWeightedSum_zero [CommSemiring R] (w : ℕ → R) :
    compositionWeightedSum w 0 = 1 := by
  simp [compositionWeightedSum, (Composition.blocks_eq_nil _).mpr rfl, composition_card]

/-- A nonempty composition is determined by its first part and the rest. -/
private def prepend (n : ℕ) (p : Σ i : Fin (n + 1), Composition (n - i.val)) :
    Composition (n + 1) :=
  ((Composition.single (p.1.val + 1) (Nat.succ_pos _)).append p.2).cast (by
    have := p.1.isLt
    omega)

private lemma prepend_bijective (n : ℕ) : Function.Bijective (prepend n) := by
  constructor
  · rintro ⟨i, c⟩ ⟨j, d⟩ h
    have hblocks := congrArg Composition.blocks h
    change (i.val + 1) :: c.blocks = (j.val + 1) :: d.blocks at hblocks
    obtain ⟨hij, hcd⟩ := List.cons.inj hblocks
    have : i = j := Fin.ext (by omega)
    subst j
    rw [Composition.ext hcd]
  · rintro ⟨l, hpos, hsum⟩
    obtain _ | ⟨b, l⟩ := l
    · simp at hsum
    cases b with
    | zero => simp at hpos
    | succ i =>
      simp only [List.sum_cons] at hsum
      let c : Composition (n - i) :=
        ⟨l, fun h => hpos (List.mem_cons_of_mem _ h), by omega⟩
      exact ⟨⟨⟨i, by omega⟩, c⟩, rfl⟩

/-- **Splitting a weighted composition sum by its first part.** For every weight $w$ and every
natural number $n$, writing $S_m$ for the weighted sum over the compositions of $m$,
$$S_{n+1} = \sum_{i=0}^{n} w(i + 1)\, S_{n-i},$$
where $i + 1$ is the first part. -/
public theorem compositionWeightedSum_succ [CommSemiring R] (w : ℕ → R) (n : ℕ) :
    compositionWeightedSum w (n + 1) =
      ∑ i ∈ range (n + 1), w (i + 1) * compositionWeightedSum w (n - i) := by
  let e := Equiv.ofBijective (prepend n) (prepend_bijective n)
  unfold compositionWeightedSum
  rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  change (((i.val + 1) :: c.blocks).map w).prod = _
  rw [List.map_cons, List.prod_cons]

private lemma sum_range_add_two [CommSemiring R] (f : ℕ → R) (n : ℕ) :
    ∑ i ∈ range (n + 2), f i = f 0 + f 1 + ∑ i ∈ range n, f (i + 2) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have h : (∑ i ∈ range n, f (i + 1 + 1)) = ∑ i ∈ range n, f (i + 2) := by
    apply Finset.sum_congr rfl
    intro i _
    congr 1
  rw [h]
  change (∑ i ∈ range n, f (i + 2)) + f 1 + f 0 = f 0 + f 1 + ∑ i ∈ range n, f (i + 2)
  ring

/-- **A two-term recurrence for weighted composition sums.** Let $w$ be a weight with values in
a commutative ring and let $a, b$ be elements with $w(j + 2) = a\,w(j + 1) + b\,w(j)$ for every
$j \ge 1$. Writing $S_m$ for the weighted sum over the compositions of $m$, for every natural
number $k$
$$S_{k+3} = (w(1) + a)\, S_{k+2} + (w(2) - a\,w(1) + b)\, S_{k+1}.$$ -/
public theorem compositionWeightedSum_recurrence [CommRing R] (w : ℕ → R) (a b : R)
    (hw : ∀ j, 1 ≤ j → w (j + 2) = a * w (j + 1) + b * w j) (k : ℕ) :
    compositionWeightedSum w (k + 3) =
      (w 1 + a) * compositionWeightedSum w (k + 2) +
        (w 2 - a * w 1 + b) * compositionWeightedSum w (k + 1) := by
  have hS3 := compositionWeightedSum_succ w (k + 2)
  have hS2 := compositionWeightedSum_succ w (k + 1)
  have hS1 := compositionWeightedSum_succ w k
  have hexp : compositionWeightedSum w (k + 3) =
      w 1 * compositionWeightedSum w (k + 2) + w 2 * compositionWeightedSum w (k + 1) +
        ∑ i ∈ range (k + 1), w (i + 3) * compositionWeightedSum w (k - i) := by
    have h := sum_range_add_two
      (fun i => w (i + 1) * compositionWeightedSum w (k + 2 - i)) (k + 1)
    have htail : (∑ i ∈ range (k + 1),
          w (i + 2 + 1) * compositionWeightedSum w (k + 2 - (i + 2))) =
        ∑ i ∈ range (k + 1), w (i + 3) * compositionWeightedSum w (k - i) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 2; omega
    rw [hS3, h, htail, Nat.sub_zero, show k + 2 - 1 = k + 1 by omega]
  have hsplit2 : compositionWeightedSum w (k + 2) =
      (∑ i ∈ range (k + 1), w (i + 2) * compositionWeightedSum w (k - i)) +
        w 1 * compositionWeightedSum w (k + 1) := by
    rw [hS2, Finset.sum_range_succ']
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 2; omega
  have hsumw : ∑ i ∈ range (k + 1), w (i + 3) * compositionWeightedSum w (k - i) =
      a * (∑ i ∈ range (k + 1), w (i + 2) * compositionWeightedSum w (k - i)) +
        b * compositionWeightedSum w (k + 1) := by
    have h1 : (∑ i ∈ range (k + 1), w (i + 3) * compositionWeightedSum w (k - i)) =
        ∑ i ∈ range (k + 1),
          (a * w (i + 2) + b * w (i + 1)) * compositionWeightedSum w (k - i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hw (i + 1) (by omega)]
    rw [h1]
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← hS1]
  linear_combination hexp + hsumw - a * hsplit2

/-- **A weighted composition sum as a product over the parts' positions.** For every weight $w$
and every natural number $n$, the weighted sum over the compositions of $n$ equals
$\sum_c \prod_{i=1}^{r} w(c_i)$, the product running over the positions $i$ of the parts of
$c = (c_1, \dots, c_r)$. -/
public theorem compositionWeightedSum_eq_sum_prod [CommSemiring R] (w : ℕ → R) (n : ℕ) :
    compositionWeightedSum w n =
      ∑ c : Composition n, ∏ i : Fin c.length, w (c.blocksFun i) := by
  unfold compositionWeightedSum
  apply Finset.sum_congr rfl
  intro c _
  rw [← c.ofFn_blocksFun, List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_apply]

end

end MetaMathlibExt
