/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset
open scoped BigOperators

/-- **A quota window characterizes when outside voters cannot change a core voting rule.**
Let $I$ be a finite set of voters with natural-number weights $w$, let $H \subseteq I$ be a set of
core voters, and let $k, q$ be natural numbers with $1 \le k \le |H|$. The weighted rule that
accepts a coalition $S \subseteq I$ exactly when its total weight is at least $q$ coincides with
the rule "at least $k$ members of $H$ are in $S$" if and only if every $k$-subset of $H$ has
total weight at least $q$ and every $(k-1)$-subset of $H$, together with all voters outside $H$,
has total weight below $q$. -/
theorem quota_rule_iff {I : Type} [Fintype I] [DecidableEq I] (w : I → ℕ) (H : Finset I)
    (k q : ℕ) (hk : 0 < k) (kh : k ≤ H.card) :
    (∀ S : Finset I, q ≤ ∑ i ∈ S, w i ↔ k ≤ (S ∩ H).card) ↔
      (∀ U ⊆ H, U.card = k → q ≤ ∑ i ∈ U, w i) ∧
        (∀ U ⊆ H, U.card = k - 1 → (∑ i ∈ U ∪ Hᶜ, w i) < q) := by
  have inclusion (U : Finset I) (hU : U⊆H) : (U∪Hᶜ)∩H=U := by
    ext i; by_cases h : i∈U
    · simp [h,hU h]
    · by_cases t : i∈H <;> simp [h,t]
  constructor
  · intro eq; constructor
    · intro U hu size; exact (eq U).mpr (by simp [inter_eq_left.mpr hu,size])
    · intro U hu size; apply lt_of_not_ge; intro reaches
      have h := (eq (U∪Hᶜ)).mp reaches; rw [inclusion U hu,size] at h; omega
  · rintro ⟨win,lose⟩ S; constructor
    · intro pos; by_contra! small
      obtain ⟨U,sub,subH,size⟩ := exists_subsuperset_card_eq
        (inter_subset_right (s₁ := S) (s₂ := H))
        (by omega : (S∩H).card≤k-1) (by omega : k-1≤H.card)
      have sub' : S ⊆ U∪Hᶜ := by
        intro i hi; by_cases t : i∈H
        · exact mem_union_left _ (sub (mem_inter.mpr ⟨hi,t⟩))
        · exact mem_union_right _ (mem_compl.mpr t)
      exact (Nat.not_le_of_gt (lose U subH size)) (pos.trans (sum_le_sum_of_subset sub'))
    · intro size; obtain ⟨U,sub,num⟩ := exists_subset_card_eq size
      exact (win U (sub.trans inter_subset_right) num).trans
        (sum_le_sum_of_subset (sub.trans inter_subset_left))

/-- **Quota criterion and a protected two-of-three weighted vote.**
The first part is `quota_rule_iff`: for a finite set $I$ of voters with natural-number weights
$w$, core voters $H \subseteq I$ and natural numbers $k, q$ with $1\le k\le|H|$, the rule
"total weight at least $q$" equals the rule "at least $k$ members of $H$" exactly when every
$k$-subset of $H$ reaches $q$ and every $(k-1)$-subset of $H$, together with all outsiders,
misses $q$. The second part concerns the six weights $31,31,28,21,2,2$ at the single quota
$58$: no coalition has total weight exactly $58$, and a coalition reaches $58$ exactly when it
contains at least two of the first three voters. Moreover, adding or removing voter $i$ changes
the outcome for exactly $32$ of the $64$ coalitions when $i$ is one of the first three voters,
and for none otherwise.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.9, p. 61, which asks to compute the six coordinate influences
of a specified weighted vote. The arbitrary-core quota characterization and the counts derived
here are not asserted by the book. -/
theorem protected_voting_quota :
    (∀ {I : Type} [Fintype I] [DecidableEq I] (w : I → ℕ) (H : Finset I) (k q : ℕ),
      0<k → k≤H.card → ((∀ S : Finset I, q≤∑ i∈S,w i ↔ k≤(S∩H).card) ↔
        (∀ U⊆H, U.card=k → q≤∑ i∈U,w i) ∧
        (∀ U⊆H, U.card=k-1 → (∑ i∈U∪Hᶜ,w i)<q))) ∧
      let w : Fin 6 → ℕ := ![31,31,28,21,2,2]
      let val := fun S : Finset (Fin 6) => ∑ i∈S,w i
      (∀ S, val S ≠ 58 ∧ (58≤val S ↔ 2≤(S∩{0,1,2}).card)) ∧
        ∀ i : Fin 6, (univ.filter (fun S : Finset (Fin 6) =>
          decide (58 ≤ val S) != decide (58 ≤ val (if i∈S then S.erase i else insert i S)))).card =
            if i.val<3 then 32 else 0 := by
  constructor
  · intro I _ _ w H k q hk kh; exact quota_rule_iff w H k q hk kh
  · decide +kernel

/-- **Influences of the protected two-of-three weighted vote.** Encode a coalition of six
voters by its membership bits $x \in$ `BoolCube 6` (voter $j$ is in the coalition when
$x_j$ is true), and let $f(x) = 1$ if the members' total weight under the weights
$31,31,28,21,2,2$ is at least $58$ and $f(x) = -1$ otherwise. Then the influence of
coordinate $i$ on $f$ is $1/2$ for each of the first three voters and $0$ for the other three. -/
theorem protected_voting_influence (i : Fin 6) :
    BooleanCube.boolInfluence (fun x : BooleanCube.BoolCube 6 =>
      if 58 ≤ ∑ j, (if x j then (![31,31,28,21,2,2] : Fin 6 → ℕ) j else 0) then (1 : ℝ)
        else -1) i = if i.val < 3 then 1 / 2 else 0 := by
  let v := fun x : BooleanCube.BoolCube 6 =>
    ∑ j, (if x j then (![31,31,28,21,2,2] : Fin 6 → ℕ) j else 0)
  have count : (univ.filter (fun x : BooleanCube.BoolCube 6 =>
      decide (58 ≤ v (BooleanCube.flipCoord x i)) != decide (58 ≤ v x))).card =
        if i.val < 3 then 32 else 0 := by
    revert i; decide +kernel
  have pt (a b : Prop) [Decidable a] [Decidable b] :
      (if (if a then (1 : ℝ) else -1) ≠ (if b then (1 : ℝ) else -1) then (1 : ℝ) else 0) =
        if (decide a != decide b) = true then 1 else 0 := by
    by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb] <;> norm_num
  rw [BooleanCube.boolInfluence_eq_expect_ite_ne (fun x => ite_eq_or_eq _ _ _)]
  change 𝔼 x, (if (if 58 ≤ v (BooleanCube.flipCoord x i) then (1 : ℝ) else -1) ≠
    (if 58 ≤ v x then (1 : ℝ) else -1) then (1 : ℝ) else 0) = _
  simp_rw [pt, expect_eq_sum_div_card, sum_boole, count]
  split_ifs <;> norm_num [Fintype.card_fun]

end MathlibExt.Complexity
