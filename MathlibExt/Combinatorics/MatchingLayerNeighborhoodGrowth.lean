/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Neighborhood exposure in matching layers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definition 4.3 and Theorem 4.4, pp. 82–83, including the independent perfect-matching
variant. Vadhan discusses unions of random perfect matchings in random expander constructions. The
exact hypergeometric transition and finite failure recurrence here concern a single fixed input
set, not all small sets at once.

Interpretation: with a uniform perfect matching, the image of a fixed $k$-set of left vertices
is a uniform $k$-subset of the right vertices, so `step` gives the hypergeometric law of the
number of newly reached vertices in one layer. With independent layers, dividing the count in
`reduce` by the $n$-th power of the number of $k$-subsets gives the probability that the
neighborhood of the fixed set after $n$ layers has size at most the cap. These probabilistic
readings are not formalized here; the declarations state counts only.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.MatchingLayerNeighborhoodGrowth
open Finset
variable {I : Type*} [DecidableEq I]

/-- **One-layer extension multiplicity.** Among $N$ right vertices of which $u$ are
already reached, count size-$k$ image sets adding exactly $j$ new vertices. Choose those
new vertices outside the neighborhood and the rest inside. The explicit guard excludes
$j>k$, where truncated natural subtraction alone would give the wrong answer.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definition 4.3 and Theorem 4.4, pp. 82–83, including the independent perfect-matching
variant. Vadhan suggests taking independent perfect matchings as layers. This is the transition
count for the image of one fixed left set. -/
def transition (N u k j : ℕ) := if j ≤ k then (N-u).choose j*u.choose (k-j) else 0

/-- **Hypergeometric transition count.** Let $G$ be a finite set and $U \subseteq G$. For all
$k$ and $j$, the number of $k$-element subsets $T$ of $G$ with $|T \setminus U| = j$ is
$\binom{|G|-|U|}{j}\binom{|U|}{k-j}$ when $j \le k$, and zero when $j > k$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definition 4.3 and Theorem 4.4, pp. 82–83, including the independent perfect-matching
variant. The source sketches expansion for the union of random perfect matchings. The exact
one-layer exposure count is derived here. -/
theorem step (G U : Finset I) (sub : U ⊆ G) (k j : ℕ) :
    #((G.powersetCard k).filter (fun T ↦ (T \ U).card=j))=transition G.card U.card k j := by
  classical
  let R := (G.powersetCard k).filter (fun T ↦ (T \ U).card=j)
  by_cases le : j ≤ k
  · let L := (G \ U).powersetCard j; let B := U.powersetCard (k-j)
    have bij : R.card=(L ×ˢ B).card := by
      apply card_bij (fun T _ ↦ (T \ U,T ∩ U))
      · intro T ht; obtain ⟨tk,sz⟩ := mem_filter.mp ht; obtain ⟨tg,ct⟩ := mem_powersetCard.mp tk
        apply mem_product.mpr
        refine ⟨mem_powersetCard.mpr ⟨?_,sz⟩,
          mem_powersetCard.mpr ⟨inter_subset_right,?_⟩⟩
        · intro i h; exact mem_sdiff.mpr ⟨tg (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
        · change (T ∩ U).card=k-j; have e := card_sdiff_add_card_inter T U; omega
      · intro A _ B _ e; have l := congrArg Prod.fst e; have r := congrArg Prod.snd e
        change A \ U=B \ U at l; change A ∩ U=B ∩ U at r; ext i
        have a := Finset.ext_iff.mp l i; have b := Finset.ext_iff.mp r i
        simp only [mem_sdiff,mem_inter] at a b; tauto
      · rintro ⟨A,B⟩ h; obtain ⟨a,b⟩ := mem_product.mp h
        obtain ⟨ag,ca⟩ := mem_powersetCard.mp a; obtain ⟨bu,cb⟩ := mem_powersetCard.mp b
        have dis : Disjoint A B := disjoint_left.mpr fun i ha hb ↦ (mem_sdiff.mp (ag ha)).2 (bu hb)
        have x : (A ∪ B) \ U=A := by
          ext i; simp only [mem_sdiff,mem_union]; have := @ag i; have := @bu i
          simp only [mem_sdiff] at *; tauto
        have y : (A ∪ B) ∩ U=B := by
          ext i; simp only [mem_inter,mem_union]; have := @ag i; have := @bu i
          simp only [mem_sdiff] at *; tauto
        refine ⟨A ∪ B,mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨union_subset (ag.trans sdiff_subset) (bu.trans sub),?_⟩,by rw [x]; exact ca⟩,
          Prod.ext x y⟩
        rw [card_union_of_disjoint dis,ca,cb]; omega
    change R.card=_; rw [transition,ite_eq_left le]
    simpa [L,B,card_sdiff_of_subset sub] using bij
  · have empty : R=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro T ht; obtain ⟨tk,sz⟩ := mem_filter.mp ht; have v := (mem_powersetCard.mp tk).2
      have s := card_le_card (sdiff_subset (s := T) (t := U)); omega)
    change R.card=_; rw [empty,card_empty,transition,ite_eq_right le]

/-- **Continuation counts on actual occupied subsets.** Append independent size-$k$
right images, returning one on final neighborhoods of size at most the chosen cap and zero
otherwise. The unnormalized count treats each sequence of image sets as one outcome.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definition 4.3 and Theorem 4.4, pp. 82–83, including the independent perfect-matching
variant. Vadhan bounds simultaneous expansion failure. Here the recursion exposes a single left
set through successive layers. -/
def extensions (G : Finset I) (k cap : ℕ) : ℕ → Finset I → ℕ
  | 0,U => if U.card ≤ cap then 1 else 0
  | n+1,U => ∑ T ∈ G.powersetCard k,extensions G k cap n (U ∪ T)

/-- **Only neighborhood size is needed for all remaining layers.** Let $G$ be a finite set,
$U \subseteq G$, and $k$, $\mathrm{cap}$, $n$ natural numbers. Define $F_0(u) = 1$ if
$u \le \mathrm{cap}$ and $0$ otherwise, and
$F_{m+1}(u) = \sum_{j=0}^{k} t(u, j) F_m(u + j)$, where $t(u, j) = \binom{|G|-u}{j}\binom{u}{k-j}$
for $j \le k$. Then the number of sequences $(T_1, \dots, T_n)$ of $k$-element subsets of $G$
with $|U \cup T_1 \cup \dots \cup T_n| \le \mathrm{cap}$ equals $F_n(|U|)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definition 4.3 and Theorem 4.4, pp. 82–83, including the independent perfect-matching
variant. Definition 4.3 concerns all left subsets up to a size limit. This reduced state
recursion is derived here for one exposure experiment. -/
theorem reduce (G : Finset I) (k cap : ℕ) (U : Finset I) (sub : U ⊆ G) (n : ℕ) :
    let F : ℕ → ℕ → ℕ := Nat.rec (fun u ↦ if u ≤ cap then 1 else 0)
      (fun _ prev u ↦ ∑ j ∈ range (k+1),transition G.card u k j*prev (u+j))
    extensions G k cap n U=F n U.card := by
  intro F; induction n generalizing U with
  | zero => rfl
  | succ n ih =>
    change (∑ T ∈ G.powersetCard k,extensions G k cap n (U ∪ T)) = _
    have sz T : (U ∪ T).card=U.card+(T \ U).card := by
      calc
        _ = (U ∪ (T \ U)).card := by congr 1; ext i; simp only [mem_union,mem_sdiff]; tauto
        _ = _ := card_union_of_disjoint disjoint_sdiff
    have map : Set.MapsTo (fun T : Finset I ↦ (T \ U).card) (↑(G.powersetCard k))
        (↑(range (k+1))) := by
      intro T ht; apply mem_range.mpr; change (T \ U).card < k+1
      have le := card_le_card (sdiff_subset (s := T) (t := U))
      have eq := (mem_powersetCard.mp ht).2; omega
    rw [← sum_fiberwise_of_maps_to map]
    apply sum_congr rfl; intro j hj
    have e := sum_eq_card_nsmul (f := fun T ↦ extensions G k cap n (U ∪ T))
      (s := (G.powersetCard k).filter (fun T ↦ (T \ U).card=j))
      (b := F n (U.card+j)) (fun T ht ↦ by
        obtain ⟨h,eq⟩ := mem_filter.mp ht
        rw [ih _ (union_subset sub (mem_powersetCard.mp h).1),sz,eq])
    simpa [step G U sub,nsmul_eq_mul] using e

end MathlibExt.Combinatorics.MatchingLayerNeighborhoodGrowth
