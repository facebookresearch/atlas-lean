/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Poset.LinearExtension
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Preorder.Finite

@[expose] public section

/-!
# Counting linear extensions of finite posets

Linear extensions of a finite poset, and their analogue with ties: the strictly monotone
surjections `σ : α → {0, …, z - 1}`, which rank the elements in `z` levels so that every element
lies strictly above the elements below it. For `z` the number of elements these are exactly the
linear extensions (`strictSurjections_card_eq_linearExtensions`).

Removing the elements of rank `0` peels a nonempty set of minimal elements off a finite poset
(`card_strictSurjections_succ_eq_sum_minimal`, and over all numbers of ranks together
`sum_card_strictSurjections_eq_sum_minimal`), and removing those of the top rank peels a
nonempty set of maximal elements (`card_strictSurjections_succ_eq_sum_maximal`). For linear
extensions, one element is peeled at a time (`card_linearExtensions_eq_sum_minimal`,
`card_linearExtensions_eq_sum_maximal`), as a sum over nonempty sets that vanishes off the
singletons is a sum over the singletons (`Finset.sum_powerset_nonempty_eq_sum_singleton`).

The **hook-length formula for rooted forests** (`card_linearExtensions_mul_prod`): if the elements
above any element of a finite poset form a chain, so that the poset is a rooted forest with its
roots at the top, then its linear extensions number `n! / ∏ₓ hₓ`, where `n` is the number of
elements and `hₓ` the number of elements below or equal to `x`.

## References

* D. E. Knuth, *The Art of Computer Programming*, vol. 3, 2nd ed., Addison-Wesley (1998),
  §5.1.4, Exercise 20 (the hook-length formula for forests).
-/

namespace FinPoset

open Finset
open scoped Nat

section StrictSurjections

variable (α : Type*) [Fintype α]

/-- **Strictly monotone surjections onto an initial segment.** Let $\alpha$ be a finite poset and
$z$ a natural number. This is the finite set of maps $\sigma : \alpha \to \{0, 1, \dots, z-1\}$
that are surjective and strictly monotone, meaning that $x < y$ implies $\sigma(x) < \sigma(y)$:
the rankings of $\alpha$ in $z$ levels, all of them used, in which every element lies strictly
above every element below it. -/
noncomputable def strictSurjections [Preorder α] (z : ℕ) : Finset (α → Fin z) := by
  classical
  exact univ.filter fun σ => Function.Surjective σ ∧ StrictMono σ

/-- **Membership in the strictly monotone surjections.** Let $\alpha$ be a finite poset and $z$ a
natural number. A map $\sigma : \alpha \to \{0, 1, \dots, z-1\}$ belongs to the strictly monotone
surjections of $\alpha$ onto $\{0, \dots, z-1\}$ if and only if $\sigma$ is surjective and strictly
monotone. -/
theorem mem_strictSurjections [Preorder α] {z : ℕ} (σ : α → Fin z) :
    σ ∈ strictSurjections α z ↔ Function.Surjective σ ∧ StrictMono σ := by
  classical
  simp [strictSurjections]

/-- **Linear extensions are the strictly monotone surjections onto all ranks.** Let $\alpha$ be a
finite poset with $n$ elements. A map $\sigma : \alpha \to \{0, 1, \dots, n-1\}$ is a linear
extension of $\alpha$ (bijective and monotone) if and only if it is surjective and strictly
monotone. -/
theorem strictSurjections_card_eq_linearExtensions [PartialOrder α] :
    strictSurjections α (Fintype.card α) = linearExtensions α := by
  ext σ
  rw [mem_strictSurjections, mem_linearExtensions]
  constructor
  · rintro ⟨hs, hm⟩
    have hb : Function.Bijective σ :=
      (Fintype.bijective_iff_surjective_and_card σ).2 ⟨hs, (Fintype.card_fin _).symm⟩
    exact ⟨hb, hm.monotone⟩
  · rintro ⟨hb, hm⟩
    exact ⟨hb.2, hm.strictMono_of_injective hb.1⟩

/-- **No strictly monotone surjection onto more ranks than elements.** Let $\alpha$ be a finite
poset with $n$ elements and let $z > n$. Then there is no strictly monotone surjective map
$\alpha \to \{0, 1, \dots, z-1\}$, since there is no surjective map at all. -/
theorem card_strictSurjections_eq_zero [Preorder α] {z : ℕ} (hz : Fintype.card α < z) :
    #(strictSurjections α z) = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  have h := Fintype.card_le_of_surjective σ ((mem_strictSurjections α σ).1 hσ).1
  rw [Fintype.card_fin] at h
  omega

/-- The number of linear extensions as the number of strictly monotone surjections onto a
number of ranks equal to the number of elements. -/
theorem card_strictSurjections_of_card_eq [PartialOrder α] {z : ℕ} (hz : Fintype.card α = z) :
    #(strictSurjections α z) = #(linearExtensions α) := by
  subst hz
  rw [strictSurjections_card_eq_linearExtensions]

end StrictSurjections

/-- The elements of `s` that `σ` sends to the rank `i`, as a finite set of `β`. -/
private noncomputable def fibre {β : Type*} {s : Finset β} {z : ℕ} (σ : s → Fin z) (i : Fin z) :
    Finset β :=
  (s.attach.filter fun x => σ x = i).map (Function.Embedding.subtype _)

private theorem mem_fibre {β : Type*} {s : Finset β} {z : ℕ} (σ : s → Fin z) (i : Fin z) (x : β) :
    x ∈ fibre σ i ↔ ∃ hx : x ∈ s, σ ⟨x, hx⟩ = i := by
  simp [fibre]

private theorem mem_fibre_iff {β : Type*} {s : Finset β} {z : ℕ} (σ : s → Fin z) (i : Fin z)
    (x : s) :
    (x : β) ∈ fibre σ i ↔ σ x = i := by
  rw [mem_fibre]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩

variable {β : Type*} [PartialOrder β] [DecidableEq β]

/-- **Minimal elements of a finite set.** For a finite subset $A$ of a partially ordered set $P$,
the minimal elements of $A$ form the subset of those $x \in A$ such that every $y \in A$ with
$y \le x$ equals $x$. -/
noncomputable def minimalElements {P : Type*} [PartialOrder P] (A : Finset P) : Finset P := by
  classical
  exact A.filter fun x ↦ ∀ y ∈ A, y ≤ x → y = x

/-- **Membership in the minimal elements.** Let $A$ be a finite subset of a partially ordered set
$P$ and let $x \in P$. Then $x$ belongs to the set of minimal elements of $A$ if and only if
$x \in A$ and every $y \in A$ with $y \le x$ equals $x$. -/
theorem mem_minimalElements {P : Type*} [PartialOrder P] (A : Finset P) (x : P) :
    x ∈ minimalElements A ↔ x ∈ A ∧ ∀ y ∈ A, y ≤ x → y = x := by
  classical
  simp only [minimalElements, Finset.mem_filter]

/-- **The minimal elements of a finite set lie in it.** For a finite subset $A$ of a partially
ordered set, the set of minimal elements of $A$ is a subset of $A$. -/
theorem minimalElements_subset {P : Type*} [PartialOrder P] (A : Finset P) :
    minimalElements A ⊆ A := fun x hx => ((mem_minimalElements A x).1 hx).1

/-- **The maximal elements of a finite set lie in it.** For a finite subset $A$ of a partially
ordered set, the set of maximal elements of $A$ is a subset of $A$. -/
theorem maximalElements_subset {P : Type*} [PartialOrder P] (A : Finset P) :
    maximalElements A ⊆ A := fun x hx => ((mem_maximalElements A x).1 hx).1

/-- **Peeling the elements of rank zero.** Let $s$ be a finite subset of a partially ordered set
and $z$ a natural number. The strictly monotone surjections $s \to \{0, 1, \dots, z\}$ correspond
to the pairs of a nonempty set $E$ of minimal elements of $s$ (the elements of rank $0$) and a
strictly monotone surjection $s \setminus E \to \{0, 1, \dots, z-1\}$ (the other ranks, lowered
by one), so that their number is the sum, over the nonempty sets $E$ of minimal elements of $s$,
of the number of strictly monotone surjections $s \setminus E \to \{0, \dots, z-1\}$. -/
theorem card_strictSurjections_succ_eq_sum_minimal (s : Finset β) (z : ℕ) :
    #(strictSurjections s (z + 1)) =
      ∑ E ∈ (minimalElements s).powerset with E.Nonempty,
        #(strictSurjections (s \ E : Finset β) z) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun σ => fibre σ 0)]
  · refine sum_congr rfl fun E hE => ?_
    rw [mem_filter, mem_powerset] at hE
    obtain ⟨hEmin, hEne⟩ := hE
    have hEs : E ⊆ s := hEmin.trans (minimalElements_subset s)
    refine card_bij'
      (fun σ hσ x => (σ ⟨x.1, (mem_sdiff.1 x.2).1⟩).pred (by
        intro h0
        have h1 := (mem_fibre_iff σ 0 ⟨x.1, (mem_sdiff.1 x.2).1⟩).2 h0
        rw [(mem_filter.1 hσ).2] at h1
        exact (mem_sdiff.1 x.2).2 h1))
      (fun g _ x => if h : x.1 ∈ E then 0 else (g ⟨x.1, mem_sdiff.2 ⟨x.2, h⟩⟩).succ)
      ?_ ?_ ?_ ?_
    · -- the lowered ranking is a strictly monotone surjection
      intro σ hσ
      obtain ⟨⟨hsurj, hmono⟩, hfib⟩ := (mem_filter.1 hσ).imp_left (mem_strictSurjections _ σ).1
      rw [mem_strictSurjections]
      refine ⟨fun k => ?_, fun x y hxy => ?_⟩
      · obtain ⟨x, hx⟩ := hsurj k.succ
        have hxE : (x : β) ∉ E := by
          rw [← hfib, mem_fibre_iff, hx]
          exact Fin.succ_ne_zero k
        refine ⟨⟨x.1, mem_sdiff.2 ⟨x.2, hxE⟩⟩, ?_⟩
        simp [hx]
      · exact Fin.pred_lt_pred_iff.2 (hmono (show (⟨x.1, _⟩ : s) < ⟨y.1, _⟩ from hxy))
    · -- the raised ranking is a strictly monotone surjection with rank-zero set `E`
      intro g hg
      obtain ⟨hsurj, hmono⟩ := (mem_strictSurjections _ g).1 hg
      refine mem_filter.2 ⟨(mem_strictSurjections _ _).2 ⟨fun k => ?_, fun x y hxy => ?_⟩, ?_⟩
      · refine Fin.cases ?_ (fun k => ?_) k
        · obtain ⟨e, he⟩ := hEne
          exact ⟨⟨e, hEs he⟩, by simp [he]⟩
        · obtain ⟨x, hx⟩ := hsurj k
          refine ⟨⟨x.1, (mem_sdiff.1 x.2).1⟩, ?_⟩
          simp [(mem_sdiff.1 x.2).2, hx]
      · by_cases hy : y.1 ∈ E
        · have hyMin := ((mem_minimalElements s y.1).1 (hEmin hy)).2 x.1 x.2 hxy.le
          exact absurd (Subtype.ext hyMin) hxy.ne
        · by_cases hx : x.1 ∈ E
          · simp [hx, hy, Fin.succ_pos]
          · simp only [hx, hy, dite_false, Fin.succ_lt_succ_iff]
            exact hmono (show (⟨x.1, _⟩ : (s \ E : Finset β)) < ⟨y.1, _⟩ from hxy)
      · ext x
        rw [mem_fibre]
        constructor
        · rintro ⟨hx, h⟩
          by_contra hxE
          simp [hxE] at h
        · intro hxE
          exact ⟨hEs hxE, by simp [hxE]⟩
    · -- raising the lowered ranking gives back the ranking
      intro σ hσ
      funext x
      by_cases hx : x.1 ∈ E
      · rw [← (mem_filter.1 hσ).2, mem_fibre_iff] at hx
        simp [hx]
      · simp [hx]
    · -- lowering the raised ranking gives back the ranking
      intro g hg
      funext x
      simp [(mem_sdiff.1 x.2).2]
  · intro σ hσ
    obtain ⟨hsurj, hmono⟩ := (mem_strictSurjections _ σ).1 hσ
    refine mem_filter.2 ⟨mem_powerset.2 fun x hx => ?_, ?_⟩
    · obtain ⟨hxs, hx0⟩ := (mem_fibre σ 0 x).1 hx
      refine (mem_minimalElements s x).2 ⟨hxs, fun y hy hyx => ?_⟩
      by_contra hne
      have := hmono (show (⟨y, hy⟩ : s) < ⟨x, hxs⟩ from
        lt_of_le_of_ne hyx fun h => hne (congrArg Subtype.val h))
      rw [hx0] at this
      exact (Fin.not_lt_zero _) this
    · obtain ⟨x, hx⟩ := hsurj 0
      exact ⟨x.1, (mem_fibre_iff σ 0 x).2 hx⟩

/-- **Peeling the elements of top rank.** Let $s$ be a finite subset of a partially ordered set
and $z$ a natural number. The strictly monotone surjections $s \to \{0, 1, \dots, z\}$ correspond
to the pairs of a nonempty set $E$ of maximal elements of $s$ (the elements of rank $z$) and a
strictly monotone surjection $s \setminus E \to \{0, 1, \dots, z-1\}$ (the other ranks), so that
their number is the sum, over the nonempty sets $E$ of maximal elements of $s$, of the number of
strictly monotone surjections $s \setminus E \to \{0, \dots, z-1\}$. -/
theorem card_strictSurjections_succ_eq_sum_maximal (s : Finset β) (z : ℕ) :
    #(strictSurjections s (z + 1)) =
      ∑ E ∈ (maximalElements s).powerset with E.Nonempty,
        #(strictSurjections (s \ E : Finset β) z) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun σ => fibre σ (Fin.last z))]
  · refine sum_congr rfl fun E hE => ?_
    rw [mem_filter, mem_powerset] at hE
    obtain ⟨hEmax, hEne⟩ := hE
    have hEs : E ⊆ s := hEmax.trans (maximalElements_subset s)
    refine card_bij'
      (fun σ hσ x => (σ ⟨x.1, (mem_sdiff.1 x.2).1⟩).castPred (by
        intro h0
        have h1 := (mem_fibre_iff σ _ ⟨x.1, (mem_sdiff.1 x.2).1⟩).2 h0
        rw [(mem_filter.1 hσ).2] at h1
        exact (mem_sdiff.1 x.2).2 h1))
      (fun g _ x => if h : x.1 ∈ E then Fin.last z
        else (g ⟨x.1, mem_sdiff.2 ⟨x.2, h⟩⟩).castSucc)
      ?_ ?_ ?_ ?_
    · intro σ hσ
      obtain ⟨⟨hsurj, hmono⟩, hfib⟩ := (mem_filter.1 hσ).imp_left (mem_strictSurjections _ σ).1
      rw [mem_strictSurjections]
      refine ⟨fun k => ?_, fun x y hxy => ?_⟩
      · obtain ⟨x, hx⟩ := hsurj k.castSucc
        have hxE : (x : β) ∉ E := by
          rw [← hfib, mem_fibre_iff, hx]
          exact Fin.castSucc_ne_last k
        refine ⟨⟨x.1, mem_sdiff.2 ⟨x.2, hxE⟩⟩, ?_⟩
        simp [hx]
      · exact Fin.castPred_lt_castPred_iff.2
          (hmono (show (⟨x.1, _⟩ : s) < ⟨y.1, _⟩ from hxy))
    · intro g hg
      obtain ⟨hsurj, hmono⟩ := (mem_strictSurjections _ g).1 hg
      refine mem_filter.2 ⟨(mem_strictSurjections _ _).2 ⟨fun k => ?_, fun x y hxy => ?_⟩, ?_⟩
      · refine Fin.lastCases ?_ (fun k => ?_) k
        · obtain ⟨e, he⟩ := hEne
          exact ⟨⟨e, hEs he⟩, by simp [he]⟩
        · obtain ⟨x, hx⟩ := hsurj k
          refine ⟨⟨x.1, (mem_sdiff.1 x.2).1⟩, ?_⟩
          simp [(mem_sdiff.1 x.2).2, hx]
      · by_cases hx : x.1 ∈ E
        · have hxMax := ((mem_maximalElements s x.1).1 (hEmax hx)).2 y.1 y.2 hxy.le
          exact absurd (Subtype.ext hxMax).symm hxy.ne
        · by_cases hy : y.1 ∈ E
          · simp [hx, hy, Fin.castSucc_lt_last]
          · simp only [hx, hy, dite_false, Fin.castSucc_lt_castSucc_iff]
            exact hmono (show (⟨x.1, _⟩ : (s \ E : Finset β)) < ⟨y.1, _⟩ from hxy)
      · ext x
        rw [mem_fibre]
        constructor
        · rintro ⟨hx, h⟩
          by_contra hxE
          simp [hxE] at h
        · intro hxE
          exact ⟨hEs hxE, by simp [hxE]⟩
    · intro σ hσ
      funext x
      by_cases hx : x.1 ∈ E
      · rw [← (mem_filter.1 hσ).2, mem_fibre_iff] at hx
        simp [hx]
      · simp [hx]
    · intro g hg
      funext x
      simp [(mem_sdiff.1 x.2).2]
  · intro σ hσ
    obtain ⟨hsurj, hmono⟩ := (mem_strictSurjections _ σ).1 hσ
    refine mem_filter.2 ⟨mem_powerset.2 fun x hx => ?_, ?_⟩
    · obtain ⟨hxs, hx0⟩ := (mem_fibre σ _ x).1 hx
      refine (mem_maximalElements s x).2 ⟨hxs, fun y hy hxy => ?_⟩
      by_contra hne
      have := hmono (show (⟨x, hxs⟩ : s) < ⟨y, hy⟩ from
        lt_of_le_of_ne hxy fun h => hne (congrArg Subtype.val h).symm)
      rw [hx0] at this
      exact absurd this (not_lt.2 (Fin.le_last _))
    · obtain ⟨x, hx⟩ := hsurj (Fin.last z)
      exact ⟨x.1, (mem_fibre_iff σ _ x).2 hx⟩

/-- **Sums over nonempty subsets that see only singletons.** Let $A$ be a finite set, $M$ an
additive commutative monoid and $f$ a function from the finite subsets of $A$ to $M$ that vanishes
on those with at least two elements. Then
the sum of $f$ over the nonempty subsets of $A$ is $\sum_{x \in A} f(\{x\})$. -/
theorem _root_.Finset.sum_powerset_nonempty_eq_sum_singleton {α M : Type*} [AddCommMonoid M]
    (A : Finset α) (f : Finset α → M) (hf : ∀ E ⊆ A, 2 ≤ #E → f E = 0) :
    ∑ E ∈ A.powerset with E.Nonempty, f E = ∑ x ∈ A, f {x} := by
  rw [← sum_subset (s₁ := A.powersetCard 1)]
  · rw [powersetCard_one, sum_map]
    rfl
  · intro E hE
    obtain ⟨hEA, hE1⟩ := mem_powersetCard.1 hE
    exact mem_filter.2 ⟨mem_powerset.2 hEA, card_pos.1 (by omega)⟩
  · intro E hE hE1
    obtain ⟨hEA, hEne⟩ := mem_filter.1 hE
    refine hf E (mem_powerset.1 hEA) ?_
    have h1 : #E ≠ 1 := fun h => hE1 (mem_powersetCard.2 ⟨mem_powerset.1 hEA, h⟩)
    have h0 : 0 < #E := card_pos.2 hEne
    omega

/-- Peeling a nonempty set `E` of elements of rank `0` or of top rank off a linear extension of
`s` leaves a linear extension of `s \ E` only when `E` is a singleton. -/
private theorem card_strictSurjections_sdiff_eq_zero {s E : Finset β} (hEs : E ⊆ s)
    (hE : 2 ≤ #E) {k : ℕ} (hk : #s = k + 1) :
    #(strictSurjections (s \ E : Finset β) k) = 0 := by
  apply card_strictSurjections_eq_zero
  rw [Fintype.card_coe, card_sdiff_of_subset hEs]
  have := card_le_card hEs
  omega

private theorem card_strictSurjections_erase {s : Finset β} {x : β} (hx : x ∈ s) {k : ℕ}
    (hk : #s = k + 1) :
    #(strictSurjections (s \ {x} : Finset β) k) = #(linearExtensions (s.erase x : Finset β)) := by
  rw [sdiff_singleton_eq_erase]
  apply card_strictSurjections_of_card_eq
  rw [Fintype.card_coe, card_erase_of_mem hx]
  omega

/-- **Peeling a minimal element off a linear extension.** Let $s$ be a nonempty finite subset of
a partially ordered set. Removing the element of rank $0$ from a linear extension of $s$ leaves
a linear extension of the rest, so that the number of linear extensions of $s$ is the sum, over
the minimal elements $x$ of $s$, of the number of linear extensions of $s \setminus \{x\}$. -/
theorem card_linearExtensions_eq_sum_minimal (s : Finset β) (hs : s.Nonempty) :
    #(linearExtensions s) =
      ∑ x ∈ minimalElements s, #(linearExtensions (s.erase x : Finset β)) := by
  obtain ⟨k, hk⟩ : ∃ k, #s = k + 1 := ⟨#s - 1, by have := hs.card_pos; omega⟩
  have hcard : Fintype.card s = k + 1 := by rw [Fintype.card_coe, hk]
  rw [← card_strictSurjections_of_card_eq s hcard, card_strictSurjections_succ_eq_sum_minimal,
    sum_powerset_nonempty_eq_sum_singleton]
  · exact sum_congr rfl fun x hx =>
      card_strictSurjections_erase (minimalElements_subset s hx) hk
  · exact fun E hE h2 => card_strictSurjections_sdiff_eq_zero
      (hE.trans (minimalElements_subset s)) h2 hk

/-- **Peeling a maximal element off a linear extension.** Let $s$ be a nonempty finite subset of
a partially ordered set. Removing the element of top rank from a linear extension of $s$ leaves
a linear extension of the rest, so that the number of linear extensions of $s$ is the sum, over
the maximal elements $x$ of $s$, of the number of linear extensions of $s \setminus \{x\}$. -/
theorem card_linearExtensions_eq_sum_maximal (s : Finset β) (hs : s.Nonempty) :
    #(linearExtensions s) =
      ∑ x ∈ maximalElements s, #(linearExtensions (s.erase x : Finset β)) := by
  obtain ⟨k, hk⟩ : ∃ k, #s = k + 1 := ⟨#s - 1, by have := hs.card_pos; omega⟩
  have hcard : Fintype.card s = k + 1 := by rw [Fintype.card_coe, hk]
  rw [← card_strictSurjections_of_card_eq s hcard, card_strictSurjections_succ_eq_sum_maximal,
    sum_powerset_nonempty_eq_sum_singleton]
  · exact sum_congr rfl fun x hx =>
      card_strictSurjections_erase (maximalElements_subset s hx) hk
  · exact fun E hE h2 => card_strictSurjections_sdiff_eq_zero
      (hE.trans (maximalElements_subset s)) h2 hk

/-- **Peeling the elements of rank zero, all numbers of ranks together.** Let $s$ be a nonempty
finite subset of a partially ordered set. The number of strictly monotone surjections of $s$ onto
$\{0, 1, \dots, z-1\}$, summed over all $z \le |s|$, equals the sum, over the nonempty sets $E$
of minimal elements of $s$, of the same number for $s \setminus E$, summed over all
$z \le |s \setminus E|$ (there are none onto more ranks than elements, by
`FinPoset.card_strictSurjections_eq_zero`). -/
theorem sum_card_strictSurjections_eq_sum_minimal (s : Finset β) (hs : s.Nonempty) :
    ∑ z ∈ range (#s + 1), #(strictSurjections s z) =
      ∑ E ∈ (minimalElements s).powerset with E.Nonempty,
        ∑ z ∈ range (#(s \ E) + 1), #(strictSurjections (s \ E : Finset β) z) := by
  have h0 : #(strictSurjections s 0) = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro σ _
    obtain ⟨x, hx⟩ := hs
    exact (σ ⟨x, hx⟩).elim0
  obtain ⟨k, hk⟩ : ∃ k, #s = k + 1 := ⟨#s - 1, by have := hs.card_pos; omega⟩
  rw [hk, sum_range_succ', h0, add_zero]
  simp_rw [card_strictSurjections_succ_eq_sum_minimal]
  rw [sum_comm]
  refine sum_congr rfl fun E hE => ?_
  obtain ⟨hEs, hEne⟩ := mem_filter.1 hE
  have hEs' : E ⊆ s := (mem_powerset.1 hEs).trans (minimalElements_subset s)
  have hcard : #(s \ E) + 1 ≤ k + 1 := by
    rw [card_sdiff_of_subset hEs', hk]
    have := hEne.card_pos
    have := card_le_card hEs'
    omega
  refine (sum_subset (range_subset_range.2 hcard) fun z hz hz' => ?_).symm
  apply card_strictSurjections_eq_zero
  rw [Fintype.card_coe]
  simp only [mem_range] at hz hz'
  omega

/-- The empty poset has exactly one linear extension. -/
theorem card_linearExtensions_of_isEmpty (α : Type*) [Fintype α] [PartialOrder α] [IsEmpty α] :
    #(linearExtensions α) = 1 := by
  refine le_antisymm ?_ (card_linearExtensions_pos α)
  calc #(linearExtensions α) ≤ #(univ : Finset (α → Fin (Fintype.card α))) := card_le_univ _
    _ = 1 := by simp

omit [DecidableEq β] in
/-- In a finite set in which the elements above any element form a chain, every element lies
below exactly one maximal element. -/
private theorem card_maximalElements_filter_le [DecidableLE β] {s : Finset β}
    (hs : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≤ y → x ≤ z → y ≤ z ∨ z ≤ y) {y : β} (hy : y ∈ s) :
    #((maximalElements s).filter (y ≤ ·)) = 1 := by
  classical
  obtain ⟨b, hyb, hb⟩ := s.exists_le_maximal hy
  have hbmax : b ∈ maximalElements s :=
    (mem_maximalElements s b).2 ⟨hb.1, fun c hc hbc => le_antisymm (hb.2 hc hbc) hbc⟩
  rw [card_eq_one]
  refine ⟨b, ext fun m => ?_⟩
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hm, hym⟩
    obtain ⟨hms, hmmax⟩ := (mem_maximalElements s m).1 hm
    rcases hs y hy m hms b hb.1 hym hyb with h | h
    · exact (hmmax b hb.1 h).symm
    · exact ((mem_maximalElements s b).1 hbmax).2 m hms h
  · rintro rfl
    exact ⟨hbmax, hyb⟩

omit [DecidableEq β] in
/-- **Hook-length formula for rooted forests.** Let $s$ be a finite subset of a partially ordered
set in which, for every $x \in s$, the elements of $s$ above $x$ form a chain, so that $s$ is a
rooted forest with its roots at the top. For $x \in s$ let $h_x$ be the number of elements
$y \in s$ with $y \le x$. Then the number $e(s)$ of linear extensions of $s$ satisfies
$$e(s) \cdot \prod_{x \in s} h_x = |s|!,$$
that is, $e(s) = |s|! / \prod_{x \in s} h_x$. -/
theorem card_linearExtensions_mul_prod [DecidableLE β] (s : Finset β)
    (hs : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≤ y → x ≤ z → y ≤ z ∨ z ≤ y) :
    #(linearExtensions s) * ∏ x ∈ s, #(s.filter (· ≤ x)) = (#s)! := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp [card_linearExtensions_of_isEmpty]
    obtain ⟨k, hk⟩ : ∃ k, #s = k + 1 := ⟨#s - 1, by have := hne.card_pos; omega⟩
    -- Removing a maximal element `m` leaves the down-sets of the other elements unchanged.
    have hstep : ∀ m ∈ maximalElements s, #(linearExtensions (s.erase m : Finset β)) *
        ∏ x ∈ s, #(s.filter (· ≤ x)) = #(s.filter (· ≤ m)) * k ! := by
      intro m hm
      obtain ⟨hms, hmmax⟩ := (mem_maximalElements s m).1 hm
      have hsub : ∀ x ∈ s.erase m, (s.erase m).filter (· ≤ x) = s.filter (· ≤ x) := by
        intro x hx
        ext y
        simp only [mem_filter, mem_erase]
        constructor
        · exact fun h => ⟨h.1.2, h.2⟩
        · rintro ⟨hys, hyx⟩
          refine ⟨⟨fun hym => ?_, hys⟩, hyx⟩
          subst hym
          exact (mem_erase.1 hx).1 (hmmax x (mem_erase.1 hx).2 hyx)
      have hih := ih (s.erase m) (erase_ssubset hms) fun x hx y hy z hz =>
        hs x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) z (mem_of_mem_erase hz)
      rw [card_erase_of_mem hms, hk, Nat.add_sub_cancel,
        prod_congr rfl fun x hx => congrArg card (hsub x hx)] at hih
      rw [← mul_prod_erase s _ hms, ← hih]
      exact Nat.mul_left_comm _ _ _
    have hsum : ∑ m ∈ maximalElements s, #(s.filter (· ≤ m)) = #s := by
      calc ∑ m ∈ maximalElements s, #(s.filter (· ≤ m))
          = ∑ m ∈ maximalElements s, ∑ y ∈ s, if y ≤ m then 1 else 0 :=
            sum_congr rfl fun m _ => card_filter _ _
        _ = ∑ y ∈ s, ∑ m ∈ maximalElements s, if y ≤ m then 1 else 0 := sum_comm
        _ = ∑ y ∈ s, 1 := by
            refine sum_congr rfl fun y hy => ?_
            rw [← card_filter, card_maximalElements_filter_le hs hy]
        _ = #s := (card_eq_sum_ones s).symm
    rw [card_linearExtensions_eq_sum_maximal s hne, sum_mul, sum_congr rfl hstep, ← sum_mul,
      hsum, hk, Nat.factorial_succ]

end FinPoset
