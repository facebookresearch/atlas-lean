/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Parsimony
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Pi

/-! # Leaves needed to fix a maximum parsimony root state

Let $S$ be a finite set of $r$ character states and $a \in S$, and let $T_k$ be the fully
bifurcating rooted tree of height $k$, with $2^k$ leaves (`fullTree`). Fitch's bottom-up pass
labels each leaf with the singleton of its state and each internal vertex whose children are
labelled $B$ and $C$ with $B * C$, which is $B \cap C$ if this set is nonempty and $B \cup C$
otherwise; the root label $X_\rho$ is the set of maximum parsimony root states
(`fitch_fullTree_eq_optimal`). The number $f^A_k$ (`minLeaves`) is the least number of leaves in
state $a$ over the characters with $X_\rho = A$, and $f_k = f^{\{a\}}_k$ is the least number of
leaves in state $a$ for which maximum parsimony reconstructs $a$, and only $a$, at the root.

## Main results

- `minLeaves_succ`: $f^A_{k+1}$ is the minimum of $f^B_k + f^C_k$ over the sets $B$, $C$ of at
  most $2^k$ states with $B * C = A$.
- `minLeaves_le_of_card_le`, `minLeaves_le_minLeaves_succ`: for $a \in A \cap B$ and
  $|B| \le |A| \le 2^k$, $f^A_k \le f^B_k$; and for $|A| \le 2^k$, $f^A_k \le f^A_{k+1}$.
- `minLeaves_succ_eq`: for $2 \le i \le k + 2$ and sets $A \ni a$ of $i$ states and $B \ni a$ of
  $i - 1$ states, $f^A_{k+1} = f^B_k = f_{k-(i-2)}$.
- `minLeaves_le_of_card_le_card`: with fewer character states, at least as many leaves in state
  $a$ are needed.
- `minLeaves_singleton_succ`: $f_{k+1}$ is the minimum of $f_{k-s} + f_{k-t}$ over
  $s, t \le k$ with $s + t + 1 \le r$.
- `minLeaves_singleton_initial`: $f_0 = 1$ and $f_k \ge 2$ for $k \ge 1$; for $r = 2p$,
  $f_k = 2$ for $1 \le k \le p$, $f_{p+1} = 3$ and $f_k \le 4$ for $p + 1 < k \le r$; for
  $r = 2p - 1$ with $p \ge 2$, $f_{p+1} = 3$.
- `minLeaves_singleton_two_four`: $f_{k+1} = f_k + f_{k-1}$ for $r = 2$ and $k \ge 1$, and
  $f_{k+1} = f_{k-1} + f_{k-2}$ for $r = 4$ and $k \ge 4$.
- `minLeaves_singleton_values`: $f_5 = 3$ for $r = 6$; $f_6 = 3$ and $f_7 = 4$ for $r = 8$;
  $f_{12} = 5$ and $f_7 = f_6 = 3$ for $r = 10$; and $f_{22} = 5$ and $f_{12} = f_{11} = 3$ for
  $r = 20$.

## Notes

The leaves of $T_k$ are the binary words of length $k$, and $f^A_k$ is defined for every finite set
$A$ of states, as $\infty$ when no character has root label $A$: when $A$ is empty or has more than
$2^k$ states.

Main Theorem 2 of Herbst and Fischer states $f_{k+1} = f_{k-p+1} + f_{k-p}$ for every even number
$r = 2p$ of states and every $k \ge r$. It holds for $r = 2$ and $r = 4$, but not for $r = 10$ or
$r = 20$: for $r = 10$ and $k = 11$, $f_{12} = 5$ while $f_7 + f_6 = 6$, and for $r = 20$ and
$k = 21$, $f_{22} = 5$ while $f_{12} + f_{11} = 6$. Its proof by induction on $k$ applies the
recursion at heights below $r$, where it can fail, as $f_5 = 3$ for $r = 6$ shows.

Not stated here: Main Theorem 2 for other even numbers of states, among them $r = 6$ and $r = 8$;
and Main Theorem 1, the recursion $f_{k+1} = 2 f_{k-1}$ for $r = 3$ and $k \ge 3$.

## References

- L. Herbst and M. Fischer, "Ancestral sequence reconstruction with maximum parsimony", Bulletin
  of Mathematical Biology 79(12) (2017), 2865–2886, https://doi.org/10.1007/s11538-017-0354-6
  (not read), with the numbering of its preprint arXiv:1702.01436v1 (the version read): Section
  1.1 (Definition 1, Equation (1) and Conjecture 1), Section 2.1 (Observation 1), Section 2.2
  (Lemma 1, Theorems 1–4 and Equations (4) and (5)) and Section 2.4 (Main Theorem 2 and Lemma 2).
- M. Steel and M. Charleston, "Five surprising properties of parsimoniously colored trees", Bulletin
  of Mathematical Biology 57 (1995), 367–375 (not read).
- W. M. Fitch, "Toward defining the course of evolution: minimum change for a specific tree
  topology", Systematic Zoology 20 (1971), 406–416 (not read).
-/

public section

namespace Domains.Biology.Phylogenetics.ParsimonyRootStateLeaves

open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning
open Cslib.Bioinformatics.Phylogenetics.Parsimony
open Finset

variable {S : Type*} [DecidableEq S]

-- The full binary tree of height `k` with unit costs, its leaf below the word `w` labelled `g w`.
private def fullTreeOn {L : Type*} : (k : ℕ) → ((Fin k → Bool) → L) → Tree L S Cost
  | 0, g => .leaf (g Fin.elim0)
  | k + 1, g => .node unitCost (fullTreeOn k fun w => g (Fin.cons false w)) unitCost
      (fullTreeOn k fun w => g (Fin.cons true w))

-- The full binary tree of height `k` with unit costs; its leaves are the binary words of length
-- `k`, and the leaf of the word `w` lies below the left child of the root if `w 0 = false`.
def fullTree (k : ℕ) : Tree (Fin k → Bool) S Cost := fullTreeOn k id

private theorem isUnitCost_fullTreeOn (k : ℕ) :
    ∀ {L : Type} (g : (Fin k → Bool) → L), IsUnitCost (fullTreeOn (S := S) k g) := by
  induction k with
  | zero => intro L g; trivial
  | succ k ih => intro L g; exact ⟨rfl, rfl, ih _, ih _⟩

-- Every edge of the full binary tree carries the unit cost.
private theorem isUnitCost_fullTree (k : ℕ) : IsUnitCost (fullTree (S := S) k) :=
  isUnitCost_fullTreeOn k id

-- Fitch's operation on two state sets.
private def fitchOp (B C : Finset S) : Finset S := if (B ∩ C).Nonempty then B ∩ C else B ∪ C

private theorem fitch_fullTreeOn (k : ℕ) : ∀ {L : Type} (g : (Fin k → Bool) → L) (σ : L → S),
    fitch σ (fullTreeOn (S := S) k g) = fitch (σ ∘ g) (fullTree (S := S) k) := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro L g σ
    simp only [fullTree, fullTreeOn, fitch]
    rw [ih, ih, ih, ih]
    rfl

-- The root set of the full binary tree of height `k + 1` is Fitch's operation on the root sets of
-- its two subtrees.
private theorem rootSet_succ (k : ℕ) (σ : (Fin (k + 1) → Bool) → S) :
    (fitch σ (fullTree (k + 1))).1 = fitchOp (fitch (fun w => σ (Fin.cons false w)) (fullTree k)).1
      (fitch (fun w => σ (Fin.cons true w)) (fullTree k)).1 := by
  conv_lhs => rw [fullTree, fullTreeOn, fitch, fitch_fullTreeOn, fitch_fullTreeOn]
  exact apply_ite Prod.fst _ _ _

private theorem fitchOp_subset (B C : Finset S) : fitchOp B C ⊆ B ∪ C := by
  unfold fitchOp
  split_ifs
  · exact inter_subset_union
  · exact subset_rfl

private theorem fitchOp_nonempty {B C : Finset S} (hB : B.Nonempty) : (fitchOp B C).Nonempty := by
  unfold fitchOp
  split_ifs with h
  · exact h
  · exact hB.mono subset_union_left

private theorem rootSet_zero (σ : (Fin 0 → Bool) → S) :
    (fitch σ (fullTree 0)).1 = {σ Fin.elim0} := rfl

-- The root set lies in the set of the leaves' states, and is nonempty.
private theorem rootSet_subset (k : ℕ) (σ : (Fin k → Bool) → S) :
    (fitch σ (fullTree k)).1 ⊆ univ.image σ ∧ (fitch σ (fullTree k)).1.Nonempty := by
  induction k with
  | zero =>
    rw [rootSet_zero, singleton_subset_iff]
    exact ⟨mem_image_of_mem σ (mem_univ _), singleton_nonempty _⟩
  | succ k ih =>
    rw [rootSet_succ]
    refine ⟨(fitchOp_subset _ _).trans (union_subset ?_ ?_), fitchOp_nonempty (ih _).2⟩
    · refine (ih _).1.trans fun x hx => ?_
      obtain ⟨w, -, rfl⟩ := mem_image.1 hx
      exact mem_image_of_mem σ (mem_univ _)
    · refine (ih _).1.trans fun x hx => ?_
      obtain ⟨w, -, rfl⟩ := mem_image.1 hx
      exact mem_image_of_mem σ (mem_univ _)

private theorem card_rootSet_le (k : ℕ) (σ : (Fin k → Bool) → S) :
    #(fitch σ (fullTree k)).1 ≤ 2 ^ k := by
  calc #(fitch σ (fullTree k)).1 ≤ #(univ.image σ) := card_le_card (rootSet_subset k σ).1
    _ ≤ #(univ : Finset (Fin k → Bool)) := card_image_le
    _ = 2 ^ k := by simp

-- Counting the leaves below the two children of the root.
private theorem card_filter_succ {k : ℕ} (p : (Fin (k + 1) → Bool) → Prop) [DecidablePred p] :
    #(univ.filter p) = #(univ.filter fun w => p (Fin.cons false w)) +
      #(univ.filter fun w => p (Fin.cons true w)) := by
  simp only [card_filter]
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    add_comm]
  rfl

-- The character that is `σ₀` below the left child of the root and `σ₁` below the right child.
private def join {k : ℕ} (σ₀ σ₁ : (Fin k → Bool) → S) : (Fin (k + 1) → Bool) → S :=
  fun v => if v 0 then σ₁ (Fin.tail v) else σ₀ (Fin.tail v)

omit [DecidableEq S] in
private theorem join_cons_false {k : ℕ} (σ₀ σ₁ : (Fin k → Bool) → S) (w : Fin k → Bool) :
    join σ₀ σ₁ (Fin.cons false w) = σ₀ w := by
  simp [join]

omit [DecidableEq S] in
private theorem join_cons_true {k : ℕ} (σ₀ σ₁ : (Fin k → Bool) → S) (w : Fin k → Bool) :
    join σ₀ σ₁ (Fin.cons true w) = σ₁ w := by
  simp [join]

/-- **Leaves needed on a full binary tree for a Fitch root set.** Let $S$ be a set of character
states, $a \in S$, $k \ge 0$ and $A$ a finite subset of $S$. Let $T_k$ be the fully bifurcating
rooted tree of height $k$, whose $2^k$ leaves are the binary words of length $k$. For a character
$\sigma$, a state $\sigma(\ell) \in S$ for each leaf $\ell$, Fitch's bottom-up pass labels each leaf
$\ell$ with $\{\sigma(\ell)\}$ and each internal vertex whose two children are labelled $B$ and $C$
with $B \cap C$ if this set is nonempty and with $B \cup C$ otherwise; $X_\rho(\sigma)$ is the label
of the root. Then $f^A_k \in \mathbb N \cup \{\infty\}$ is the minimum, over the characters $\sigma$
with $X_\rho(\sigma) = A$, of the number of leaves $\ell$ with $\sigma(\ell) = a$, and
$f^A_k = \infty$ when there is no such character.

Source: introduced here, for the number $f^A_{k,r}$ of L. Herbst and M. Fischer, Bull. Math. Biol.
79(12) (2017) 2865–2886 (not read), numbering of arXiv:1702.01436v1 (the version read), Section 1.1,
defined there for a set of $r \ge 2$ states, $a \in A$ and $|A| \le 2^k$; its $f_{k,r}$ is
$f^{\{a\}}_k$. -/
noncomputable def minLeaves (a : S) (k : ℕ) (A : Finset S) : ℕ∞ :=
  ⨅ (σ : (Fin k → Bool) → S) (_ : (fitch σ (fullTree k)).1 = A),
    (#(univ.filter fun w => σ w = a) : ℕ∞)

private theorem minLeaves_le (a : S) {k : ℕ} (σ : (Fin k → Bool) → S) :
    minLeaves a k (fitch σ (fullTree k)).1 ≤ #(univ.filter fun w => σ w = a) := by
  unfold minLeaves
  exact iInf_le_of_le σ (iInf_le_of_le rfl le_rfl)

private theorem le_minLeaves {a : S} {k : ℕ} {A : Finset S} {x : ℕ∞}
    (h : ∀ σ : (Fin k → Bool) → S, (fitch σ (fullTree k)).1 = A →
      x ≤ #(univ.filter fun w => σ w = a)) : x ≤ minLeaves a k A :=
  le_iInf₂ h

private theorem le_minLeaves_add {a : S} {k : ℕ} {B C : Finset S} {x : ℕ∞}
    (h : ∀ σ₀ σ₁ : (Fin k → Bool) → S, (fitch σ₀ (fullTree k)).1 = B →
      (fitch σ₁ (fullTree k)).1 = C →
      x ≤ #(univ.filter fun w => σ₀ w = a) + #(univ.filter fun w => σ₁ w = a)) :
    x ≤ minLeaves a k B + minLeaves a k C := by
  unfold minLeaves
  rw [ENat.iInf₂_add]
  refine le_iInf₂ fun σ₀ h₀ => ?_
  rw [ENat.add_iInf₂]
  exact le_iInf₂ fun σ₁ h₁ => h σ₀ σ₁ h₀ h₁

/-- **Recursion over the height for the leaves needed for a Fitch root set.** Let $S$ be a set of
character states and $a \in S$. For $k \ge 0$ let $T_k$ be the fully bifurcating rooted tree of
height $k$, with $2^k$ leaves. For a character $\sigma$, a state for each leaf, let $X_\rho(\sigma)$
be the root label of Fitch's bottom-up pass, which labels a leaf $\ell$ with $\{\sigma(\ell)\}$ and
a vertex whose children are labelled $B$ and $C$ with $B * C$, where $B * C = B \cap C$ if this set
is nonempty and $B * C = B \cup C$ otherwise. For a finite $A \subseteq S$ let
$f^A_k \in \mathbb N \cup \{\infty\}$ be the minimum number of leaves in state $a$ over the
characters $\sigma$ with $X_\rho(\sigma) = A$, and $\infty$ if there is none. Then for every
$k \ge 0$ and every finite $A \subseteq S$,

$$f^A_{k+1} = \min\{f^B_k + f^C_k : |B| \le 2^k,\ |C| \le 2^k,\ B * C = A\},$$

the minimum being over the finite sets $B, C \subseteq S$, and the minimum of the empty set being
$\infty$.

Source: L. Herbst and M. Fischer, Bull. Math. Biol. 79(12) (2017) 2865–2886 (not read), numbering of
arXiv:1702.01436v1 (the version read), Section 1.1, Definition 1 and Equation (1), for a set of
$r \ge 2$ states, with the minimum over all sets $B, C$ of at most $2^k$ states; the proof is
derived here. -/
theorem minLeaves_succ (a : S) (k : ℕ) (A : Finset S) :
    minLeaves a (k + 1) A = ⨅ (B : Finset S) (C : Finset S)
      (_ : #B ≤ 2 ^ k ∧ #C ≤ 2 ^ k ∧ (if (B ∩ C).Nonempty then B ∩ C else B ∪ C) = A),
      minLeaves a k B + minLeaves a k C := by
  apply le_antisymm
  · refine le_iInf fun B => le_iInf fun C => le_iInf fun ⟨_, _, hA⟩ => ?_
    refine le_minLeaves_add fun σ₀ σ₁ h₀ h₁ => ?_
    have hX : (fitch (join σ₀ σ₁) (fullTree (k + 1))).1 = A := by
      rw [rootSet_succ]
      simp only [join_cons_false, join_cons_true]
      rw [show (fun w => σ₀ w) = σ₀ from rfl, show (fun w => σ₁ w) = σ₁ from rfl, h₀, h₁]
      exact hA
    have hc : (#(univ.filter fun w => join σ₀ σ₁ w = a) : ℕ∞) =
        #(univ.filter fun w => σ₀ w = a) + #(univ.filter fun w => σ₁ w = a) := by
      rw [card_filter_succ]
      simp only [join_cons_false, join_cons_true]
      push_cast
      rfl
    calc minLeaves a (k + 1) A
        = minLeaves a (k + 1) (fitch (join σ₀ σ₁) (fullTree (k + 1))).1 := by rw [hX]
      _ ≤ _ := minLeaves_le a _
      _ = _ := hc
  · refine le_iInf fun σ => le_iInf fun hσ => ?_
    refine iInf_le_of_le (fitch (fun w => σ (Fin.cons false w)) (fullTree k)).1 <|
      iInf_le_of_le (fitch (fun w => σ (Fin.cons true w)) (fullTree k)).1 <|
      iInf_le_of_le ⟨card_rootSet_le _ _, card_rootSet_le _ _, ?_⟩ ?_
    · rw [← hσ, rootSet_succ]
      rfl
    · calc minLeaves a k (fitch (fun w => σ (Fin.cons false w)) (fullTree k)).1 +
            minLeaves a k (fitch (fun w => σ (Fin.cons true w)) (fullTree k)).1
          ≤ (#(univ.filter fun w => σ (Fin.cons false w) = a) : ℕ∞) +
            #(univ.filter fun w => σ (Fin.cons true w) = a) :=
            add_le_add (minLeaves_le a _) (minLeaves_le a _)
        _ = #(univ.filter fun w => σ w = a) := by
            rw [card_filter_succ (fun w => σ w = a)]
            push_cast
            rfl

private theorem card_filter_zero (σ : (Fin 0 → Bool) → S) (a : S) :
    #(univ.filter fun w => σ w = a) = if σ Fin.elim0 = a then 1 else 0 := by
  rw [card_filter, Fintype.sum_unique]
  congr 2

private theorem minLeaves_zero (a : S) (A : Finset S) :
    minLeaves a 0 A = if #A = 1 then (if a ∈ A then 1 else 0) else ⊤ := by
  apply le_antisymm
  · split_ifs with h1 ha
    · obtain ⟨s, rfl⟩ := card_eq_one.1 h1
      have hs : s = a := (mem_singleton.1 ha).symm
      refine (minLeaves_le a (fun _ => s)).trans ?_
      rw [card_filter_zero]
      simp [hs]
    · obtain ⟨s, rfl⟩ := card_eq_one.1 h1
      have hs : s ≠ a := fun h => ha (mem_singleton.2 h.symm)
      refine (minLeaves_le a (fun _ => s)).trans ?_
      rw [card_filter_zero]
      simp [hs]
    · exact le_top
  · refine le_minLeaves fun σ hσ => ?_
    rw [rootSet_zero] at hσ
    subst hσ
    rw [card_filter_zero]
    by_cases h : σ Fin.elim0 = a
    · simp [h]
    · have h' : a ≠ σ Fin.elim0 := fun e => h e.symm
      simp [h, h']

private theorem minLeaves_succ_le (a : S) {k : ℕ} {A B C : Finset S} (hB : #B ≤ 2 ^ k)
    (hC : #C ≤ 2 ^ k) (h : fitchOp B C = A) :
    minLeaves a (k + 1) A ≤ minLeaves a k B + minLeaves a k C := by
  rw [minLeaves_succ]
  exact iInf_le_of_le B (iInf_le_of_le C (iInf_le_of_le ⟨hB, hC, h⟩ le_rfl))

private theorem le_minLeaves_succ {a : S} {k : ℕ} {A : Finset S} {x : ℕ∞}
    (h : ∀ B C : Finset S, #B ≤ 2 ^ k → #C ≤ 2 ^ k → fitchOp B C = A →
      x ≤ minLeaves a k B + minLeaves a k C) : x ≤ minLeaves a (k + 1) A := by
  rw [minLeaves_succ]
  exact le_iInf fun B => le_iInf fun C => le_iInf fun ⟨hB, hC, hA⟩ => h B C hB hC hA

private theorem minLeaves_eq_top (a : S) {k : ℕ} {A : Finset S} (h : A = ∅ ∨ 2 ^ k < #A) :
    minLeaves a k A = ⊤ := by
  refine top_le_iff.1 (le_minLeaves fun σ hσ => ?_)
  rcases h with rfl | h
  · exact absurd (rootSet_subset k σ).2 (by rw [hσ]; simp)
  · exact absurd (card_rootSet_le k σ) (by rw [hσ]; omega)

private theorem one_le_minLeaves {a : S} {k : ℕ} {A : Finset S} (ha : a ∈ A) :
    1 ≤ minLeaves a k A := by
  refine le_minLeaves fun σ hσ => ?_
  obtain ⟨w, -, hw⟩ := mem_image.1 ((rootSet_subset k σ).1 (hσ ▸ ha))
  exact_mod_cast card_pos.2 ⟨w, mem_filter.2 ⟨mem_univ _, hw⟩⟩

private theorem fitchOp_self (B : Finset S) (hB : B.Nonempty) : fitchOp B B = B := by
  simp [fitchOp, hB]

private theorem fitchOp_of_disjoint {B C : Finset S} (h : Disjoint B C) : fitchOp B C = B ∪ C := by
  simp [fitchOp, disjoint_iff_inter_eq_empty.1 h]

-- A nonempty set of at most `2 ^ (k + 1)` states splits into two nonempty disjoint parts of at most
-- `2 ^ k` states each, the first containing a given element of it.
private theorem exists_split {k : ℕ} {A : Finset S} {x : S} (hx : x ∈ A) (h2 : 2 ≤ #A)
    (hA : #A ≤ 2 ^ (k + 1)) : ∃ B ⊆ A, x ∈ B ∧ #B ≤ 2 ^ k ∧ #(A \ B) ≤ 2 ^ k ∧
      (A \ B).Nonempty ∧ #B = min (2 ^ k) (#A - 1) := by
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  obtain ⟨B, hxB, hBA, hB⟩ := exists_subsuperset_card_eq (s := {x}) (t := A)
    (n := min (2 ^ k) (#A - 1)) (singleton_subset_iff.2 hx)
    (by rw [card_singleton]; omega) (by omega)
  have hsd : #(A \ B) = #A - #B := card_sdiff_of_subset hBA
  refine ⟨B, hBA, singleton_subset_iff.1 hxB, by omega, by rw [pow_succ] at hA; omega, ?_, hB⟩
  rw [← card_pos]
  omega

private theorem minLeaves_eq_zero (a : S) (k : ℕ) {A : Finset S} (ha : a ∉ A) (hne : A.Nonempty)
    (hA : #A ≤ 2 ^ k) : minLeaves a k A = 0 := by
  induction k generalizing A with
  | zero =>
    have h1 : #A = 1 := by have := hne.card_pos; simp at hA; omega
    rw [minLeaves_zero]
    simp [h1, ha]
  | succ k ih =>
    refine le_antisymm ?_ zero_le
    by_cases h1 : #A = 1
    · have hk : #A ≤ 2 ^ k := by have := @Nat.one_le_two_pow k; omega
      calc minLeaves a (k + 1) A ≤ minLeaves a k A + minLeaves a k A :=
            minLeaves_succ_le a hk hk (fitchOp_self A hne)
        _ = 0 := by rw [ih ha hne hk, add_zero]
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨B, hBA, hxB, hB, hC, hCne, -⟩ :=
        exists_split hx (by have := card_pos.2 ⟨x, hx⟩; omega) hA
      have hBne : B.Nonempty := ⟨x, hxB⟩
      calc minLeaves a (k + 1) A ≤ minLeaves a k B + minLeaves a k (A \ B) :=
            minLeaves_succ_le a hB hC (by
              rw [fitchOp_of_disjoint disjoint_sdiff, union_sdiff_of_subset hBA])
        _ = 0 := by
          rw [ih (fun h => ha (hBA h)) hBne hB, ih (fun h => ha (mem_sdiff.1 h).1) hCne hC,
            add_zero]

private theorem le_of_step {F : ℕ → ℕ∞} {k : ℕ} (h : ∀ j < k, F j ≤ F (j + 1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ k) : F i ≤ F j := by
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            exact le_rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · exact (ih (by omega) (by omega)).trans (h j (by omega))
    · obtain rfl : i = j + 1 := by omega
      exact le_rfl

private theorem minLeaves_zero_singleton (a : S) : minLeaves a 0 {a} = 1 := by
  simp [minLeaves_zero]

variable [Fintype S]

-- The upper bound in the recursion for the leaves needed for `{a}`, from the values at height `m`.
private theorem singleton_succ_le (a : S) {m : ℕ}
    (hP : ∀ A, a ∈ A → #A ≤ 2 ^ m → minLeaves a m A = minLeaves a (m + 1 - #A) {a})
    {s t : ℕ} (hst : s + t + 1 ≤ Fintype.card S) :
    minLeaves a (m + 1) {a} ≤ minLeaves a (m - s) {a} + minLeaves a (m - t) {a} := by
  have hm : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  have hr : #(univ.erase a) = Fintype.card S - 1 := by
    rw [card_erase_of_mem (mem_univ a), card_univ]
  obtain ⟨S₁, hS₁, hS₁c⟩ := exists_subset_card_eq (s := univ.erase a) (n := min s m) (by omega)
  obtain ⟨T₁, hT₁, hT₁c⟩ := exists_subset_card_eq (s := univ.erase a \ S₁) (n := min t m)
    (by rw [card_sdiff_of_subset hS₁]; omega)
  have haS : a ∉ S₁ := fun h => by simpa using hS₁ h
  have haT : a ∉ T₁ := fun h => by simpa using (mem_sdiff.1 (hT₁ h)).1
  have hST : S₁ ∩ T₁ = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    exact (mem_sdiff.1 (hT₁ (mem_inter.1 hx).2)).2 (mem_inter.1 hx).1
  have hBC : insert a S₁ ∩ insert a T₁ = {a} := by
    rw [← insert_inter_distrib, hST]
    rfl
  have hB : #(insert a S₁) = min s m + 1 := by rw [card_insert_of_notMem haS, hS₁c]
  have hC : #(insert a T₁) = min t m + 1 := by rw [card_insert_of_notMem haT, hT₁c]
  calc minLeaves a (m + 1) {a} ≤ minLeaves a m (insert a S₁) + minLeaves a m (insert a T₁) :=
        minLeaves_succ_le a (by omega) (by omega) (by rw [fitchOp, hBC]; simp)
    _ = minLeaves a (m - s) {a} + minLeaves a (m - t) {a} := by
        rw [hP _ (mem_insert_self a S₁) (by omega), hP _ (mem_insert_self a T₁) (by omega), hB, hC]
        congr 2 <;> omega

-- The leaves needed for a set containing `a` depend only on its size, through the leaves needed for
-- `{a}` on a lower tree; and the leaves needed for `{a}` do not decrease with the height.
omit [Fintype S] in
private theorem minLeaves_main [Finite S] (a : S) (k : ℕ) :
    (∀ j ≤ k, ∀ A, a ∈ A → #A ≤ 2 ^ j → minLeaves a j A = minLeaves a (j + 1 - #A) {a}) ∧
    (∀ j < k, minLeaves a j {a} ≤ minLeaves a (j + 1) {a}) := by
  have := Fintype.ofFinite S
  induction k with
  | zero =>
    refine ⟨fun j hj A ha hA => ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    obtain rfl : j = 0 := by omega
    have : A = {a} := by
      refine eq_singleton_iff_unique_mem.2 ⟨ha, fun x hx => ?_⟩
      exact card_le_one.1 (by simpa using hA) x hx a ha
    subst this
    rfl
  | succ k ih =>
    obtain ⟨hP, hM⟩ := ih
    -- the leaves needed for `{a}` do not decrease from height `k` to `k + 1`
    have hstep : minLeaves a k {a} ≤ minLeaves a (k + 1) {a} := by
      rcases k with _ | k
      · rw [minLeaves_zero_singleton]
        exact one_le_minLeaves (mem_singleton_self a)
      · refine le_minLeaves_succ fun B C hB hC h => ?_
        unfold fitchOp at h
        split_ifs at h with hne
        · have haB : a ∈ B := (mem_inter.1 (h ▸ mem_singleton_self a)).1
          have haC : a ∈ C := (mem_inter.1 (h ▸ mem_singleton_self a)).2
          have hBpos := card_pos.2 ⟨a, haB⟩
          have hCpos := card_pos.2 ⟨a, haC⟩
          have hu := card_union_add_card_inter B C
          rw [h, card_singleton] at hu
          have hle := card_le_univ (B ∪ C)
          rw [hP (k + 1) le_rfl B haB hB, hP (k + 1) le_rfl C haC hC]
          calc minLeaves a (k + 1) {a}
              ≤ minLeaves a (k - (#B - 1)) {a} + minLeaves a (k - (#C - 1)) {a} :=
                singleton_succ_le a (hP k (by omega)) (by omega)
            _ ≤ minLeaves a (k + 1 + 1 - #B) {a} + minLeaves a (k + 1 + 1 - #C) {a} :=
                add_le_add (le_of_step hM (by omega) (by omega))
                  (le_of_step hM (by omega) (by omega))
        · have hBC : B ∩ C = ∅ := not_nonempty_iff_eq_empty.1 hne
          by_cases hB0 : B = ∅
          · rw [minLeaves_eq_top a (Or.inl hB0), top_add]
            exact le_top
          by_cases hC0 : C = ∅
          · rw [minLeaves_eq_top a (Or.inl hC0), add_top]
            exact le_top
          exfalso
          obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hB0
          obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 hC0
          have hxa : x = a := mem_singleton.1 (h ▸ mem_union_left C hx)
          have hya : y = a := mem_singleton.1 (h ▸ mem_union_right B hy)
          exact hne ⟨a, mem_inter.2 ⟨hxa ▸ hx, hya ▸ hy⟩⟩
    -- the values at height `k + 1`
    have hnew : ∀ A, a ∈ A → #A ≤ 2 ^ (k + 1) →
        minLeaves a (k + 1) A = minLeaves a (k + 1 + 1 - #A) {a} := by
      intro A ha hA
      have hApos := card_pos.2 ⟨a, ha⟩
      by_cases h1 : #A = 1
      · have : A = {a} := by
          refine eq_singleton_iff_unique_mem.2 ⟨ha, fun x hx => ?_⟩
          exact card_le_one.1 (by omega) x hx a ha
        subst this
        rfl
      have hk : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      apply le_antisymm
      · obtain ⟨b, hb, hba⟩ := exists_mem_ne (by omega : 1 < #A) a
        by_cases hA' : #A - 1 ≤ 2 ^ k
        · have hBc : #(A.erase b) = #A - 1 := card_erase_of_mem hb
          calc minLeaves a (k + 1) A ≤ minLeaves a k (A.erase b) + minLeaves a k {b} :=
                minLeaves_succ_le a (by omega) (by simp; omega) (by
                  rw [fitchOp_of_disjoint (by simp), union_comm, ← insert_eq, insert_erase hb])
            _ = minLeaves a (k + 1 + 1 - #A) {a} := by
                rw [hP k le_rfl _ (mem_erase.2 ⟨hba.symm, ha⟩) (by omega),
                  minLeaves_eq_zero a k (by simpa using hba.symm) (singleton_nonempty b)
                    (by simp; omega), add_zero, hBc]
                congr 1
                omega
        · obtain ⟨B, haB, hBA, hBc⟩ := exists_subsuperset_card_eq (s := {a}) (t := A)
            (n := 2 ^ k) (singleton_subset_iff.2 ha) (by simp; omega) (by omega)
          have hsd : #(A \ B) = #A - #B := card_sdiff_of_subset hBA
          have hCne : (A \ B).Nonempty := by rw [← card_pos]; omega
          calc minLeaves a (k + 1) A ≤ minLeaves a k B + minLeaves a k (A \ B) :=
                minLeaves_succ_le a (by omega) (by omega) (by
                  rw [fitchOp_of_disjoint disjoint_sdiff, union_sdiff_of_subset hBA])
            _ = minLeaves a (k + 1 + 1 - #A) {a} := by
                rw [hP k le_rfl B (singleton_subset_iff.1 haB) (by omega),
                  minLeaves_eq_zero a k (fun h => (mem_sdiff.1 h).2 (singleton_subset_iff.1 haB))
                    hCne (by omega), add_zero, hBc]
                congr 1
                omega
      · refine le_minLeaves_succ fun B C hB hC h => ?_
        unfold fitchOp at h
        split_ifs at h with hne
        · have haB : a ∈ B := (mem_inter.1 (h ▸ ha)).1
          have haC : a ∈ C := (mem_inter.1 (h ▸ ha)).2
          have hAB : #A ≤ #B := card_le_card (h ▸ inter_subset_left)
          have hAC : #A ≤ #C := card_le_card (h ▸ inter_subset_right)
          rw [hP k le_rfl B haB hB, hP k le_rfl C haC hC]
          by_cases hAk : #A ≤ k + 1
          · have hu := card_union_add_card_inter B C
            rw [h] at hu
            have hle := card_le_univ (B ∪ C)
            calc minLeaves a (k + 1 + 1 - #A) {a}
                = minLeaves a (k + 1 - #A + 1) {a} := by congr 1; omega
              _ ≤ minLeaves a (k + 1 - #A - (#B - #A)) {a} +
                  minLeaves a (k + 1 - #A - (#C - #A)) {a} :=
                  singleton_succ_le a (hP (k + 1 - #A) (by omega)) (by omega)
              _ = minLeaves a (k + 1 - #B) {a} + minLeaves a (k + 1 - #C) {a} := by
                  congr 2 <;> omega
          · rw [show k + 1 + 1 - #A = 0 by omega, minLeaves_zero_singleton]
            have h1B := one_le_minLeaves (k := k) haB
            rw [hP k le_rfl B haB hB] at h1B
            exact h1B.trans le_self_add
        · have hBC : Disjoint B C := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne)
          have hcard := card_union_of_disjoint hBC
          rw [h] at hcard
          by_cases hB0 : B = ∅
          · rw [minLeaves_eq_top a (Or.inl hB0), top_add]
            exact le_top
          by_cases hC0 : C = ∅
          · rw [minLeaves_eq_top a (Or.inl hC0), add_top]
            exact le_top
          have hBpos := card_pos.2 (nonempty_iff_ne_empty.2 hB0)
          have hCpos := card_pos.2 (nonempty_iff_ne_empty.2 hC0)
          rcases mem_union.1 (h ▸ ha) with haB | haC
          · rw [hP k le_rfl B haB hB]
            exact (le_of_step hM (by omega) (by omega)).trans le_self_add
          · rw [hP k le_rfl C haC hC]
            exact (le_of_step hM (by omega) (by omega)).trans le_add_self
    refine ⟨fun j hj A ha hA => ?_, fun j hj => ?_⟩
    · rcases Nat.lt_or_ge j (k + 1) with hlt | hge
      · exact hP j (by omega) A ha hA
      · obtain rfl : j = k + 1 := by omega
        exact hnew A ha hA
    · rcases Nat.lt_or_ge j k with hlt | hge
      · exact hM j hlt
      · obtain rfl : j = k := by omega
        exact hstep

omit [Fintype S] in
/-- **A larger Fitch root set containing a state needs no more leaves in that state.** Let $S$ be a
finite set of character states and $a \in S$. For $k \ge 0$ let $T_k$ be the fully bifurcating
rooted tree of height $k$, with $2^k$ leaves. For a character $\sigma$, a state for each leaf, let
$X_\rho(\sigma)$ be the root label of Fitch's bottom-up pass, which labels a leaf $\ell$ with
$\{\sigma(\ell)\}$ and a vertex whose children are labelled $B$ and $C$ with $B \cap C$ if this set
is nonempty and with $B \cup C$ otherwise. For $A \subseteq S$ let
$f^A_k \in \mathbb N \cup \{\infty\}$ be the minimum number of leaves in state $a$ over the
characters $\sigma$ with $X_\rho(\sigma) = A$, and $\infty$ if there is none. Then for every
$k \ge 0$ and all $A, B \subseteq S$ with $a \in A$, $a \in B$ and $|B| \le |A| \le 2^k$,
$f^A_k \le f^B_k$.

Source: L. Herbst and M. Fischer, Bull. Math. Biol. 79(12) (2017) 2865–2886 (not read), numbering of
arXiv:1702.01436v1 (the version read), Theorem 1, for $k \ge 1$ and $r \ge 2$ states, where the
quantities are defined; the statement for $k = 0$ and the proof are derived here. -/
theorem minLeaves_le_of_card_le [Finite S] (a : S) (k : ℕ) {A B : Finset S} (haA : a ∈ A)
    (haB : a ∈ B) (hBA : #B ≤ #A) (hA : #A ≤ 2 ^ k) : minLeaves a k A ≤ minLeaves a k B := by
  obtain ⟨hP, hM⟩ := minLeaves_main a k
  have hB := card_pos.2 ⟨a, haB⟩
  rw [hP k le_rfl A haA hA, hP k le_rfl B haB (hBA.trans hA)]
  exact le_of_step hM (by omega) (by omega)

omit [Fintype S] in
/-- **The leaves needed for a Fitch root set do not decrease with the height.** Let $S$ be a finite
set of character states and $a \in S$. For $k \ge 0$ let $T_k$ be the fully bifurcating rooted tree
of height $k$, with $2^k$ leaves. For a character $\sigma$, a state for each leaf, let
$X_\rho(\sigma)$ be the root label of Fitch's bottom-up pass, which labels a leaf $\ell$ with
$\{\sigma(\ell)\}$ and a vertex whose children are labelled $B$ and $C$ with $B \cap C$ if this set
is nonempty and with $B \cup C$ otherwise. For $A \subseteq S$ let
$f^A_k \in \mathbb N \cup \{\infty\}$ be the minimum number of leaves in state $a$ over the
characters $\sigma$ with $X_\rho(\sigma) = A$, and $\infty$ if there is none. Then for every
$k \ge 0$ and every $A \subseteq S$ with $|A| \le 2^k$, $f^A_k \le f^A_{k+1}$.

Source: L. Herbst and M. Fischer, Bull. Math. Biol. 79(12) (2017) 2865–2886 (not read), numbering of
arXiv:1702.01436v1 (the version read), Theorem 2, for $r \ge 2$ states, where the quantities are
defined; the proof is derived here. -/
theorem minLeaves_le_minLeaves_succ [Finite S] (a : S) (k : ℕ) {A : Finset S}
    (hA : #A ≤ 2 ^ k) :
    minLeaves a k A ≤ minLeaves a (k + 1) A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · rw [minLeaves_eq_top a (Or.inl rfl), minLeaves_eq_top a (Or.inl rfl)]
  by_cases ha : a ∈ A
  · obtain ⟨hP, hM⟩ := minLeaves_main a (k + 1)
    have hApos := card_pos.2 hne
    rw [hP k (by omega) A ha hA, hP (k + 1) le_rfl A ha (hA.trans (by rw [pow_succ]; omega))]
    exact le_of_step hM (by omega) (by omega)
  · rw [minLeaves_eq_zero a k ha hne hA]
    exact zero_le

omit [Fintype S] in
/-- **A Fitch root set reduces to one with a state fewer on the tree one level lower.** Let $S$ be a
finite set of character states and $a \in S$. For $k \ge 0$ let $T_k$ be the fully bifurcating
rooted tree of height $k$, with $2^k$ leaves. For a character $\sigma$, a state for each leaf, let
$X_\rho(\sigma)$ be the root label of Fitch's bottom-up pass, which labels a leaf $\ell$ with
$\{\sigma(\ell)\}$ and a vertex whose children are labelled $B$ and $C$ with $B \cap C$ if this set
is nonempty and with $B \cup C$ otherwise. For $A \subseteq S$ let
$f^A_k \in \mathbb N \cup \{\infty\}$ be the minimum number of leaves in state $a$ over the
characters $\sigma$ with $X_\rho(\sigma) = A$, and $\infty$ if there is none, and let
$f_k = f^{\{a\}}_k$. Let $k \ge 0$ and $2 \le i \le k + 2$, and let $A, B \subseteq S$ with
$a \in A$, $a \in B$, $|A| = i$ and $|B| = i - 1$. Then $f^A_{k+1} = f^B_k$ and
$f^B_k = f_{k-(i-2)}$.

Source: L. Herbst and M. Fischer, Bull. Math. Biol. 79(12) (2017) 2865–2886 (not read), numbering of
arXiv:1702.01436v1 (the version read), Theorem 3, for $r \ge 2$ states, where the quantities are
defined; the proof is derived here. -/
theorem minLeaves_succ_eq [Finite S] (a : S) (k : ℕ) {A B : Finset S} {i : ℕ} (hi : 2 ≤ i)
    (hik : i ≤ k + 2) (haA : a ∈ A) (haB : a ∈ B) (hA : #A = i) (hB : #B = i - 1) :
    minLeaves a (k + 1) A = minLeaves a k B ∧ minLeaves a k B = minLeaves a (k - (i - 2)) {a} := by
  obtain ⟨hP, -⟩ := minLeaves_main a (k + 1)
  have hk : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  have hk' : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  rw [hP (k + 1) le_rfl A haA (by omega), hP k (by omega) B haB (by omega), hA, hB]
  constructor <;> congr 1 <;> omega

/-- **Min-plus recursion for the leaves needed to fix a maximum parsimony root state.** Let $S$ be a
finite set of character states and $a \in S$. For $k \ge 0$ let $T_k$ be the fully bifurcating
rooted tree of height $k$, with $2^k$ leaves. For a character $\sigma$, a state for each leaf, let
$X_\rho(\sigma)$ be the root label of Fitch's bottom-up pass, which labels a leaf $\ell$ with
$\{\sigma(\ell)\}$ and a vertex whose children are labelled $B$ and $C$ with $B \cap C$ if this set
is nonempty and with $B \cup C$ otherwise. For $A \subseteq S$ let
$f^A_k \in \mathbb N \cup \{\infty\}$ be the minimum number of leaves in state $a$ over the
characters $\sigma$ with $X_\rho(\sigma) = A$, and $\infty$ if there is none, and let
$f_k = f^{\{a\}}_k$ and $r = |S|$. Then for every $k \ge 0$,

$$f_{k+1} = \min\{f_{k-s} + f_{k-t} : s, t \in \{0, \dots, k\},\ s + t + 1 \le r\}.$$

Source: L. Herbst and M. Fischer, Bull. Math. Biol. 79(12) (2017) 2865–2886 (not read), numbering of
arXiv:1702.01436v1 (the version read), Section 2.2, Equations (4) and (5), which state, for
$r \ge 2$ states and where the quantities are defined, that $f_{k+1}$ is the minimum of
$f_{k-s} + f_{k-r+1+s}$ over $s \in \{0, \dots, r - 1\}$; the statement for every $k$ and the proof
are derived here. -/
theorem minLeaves_singleton_succ (a : S) (k : ℕ) :
    minLeaves a (k + 1) {a} = ⨅ (s : ℕ) (t : ℕ) (_ : s ≤ k ∧ t ≤ k ∧ s + t + 1 ≤ Fintype.card S),
      minLeaves a (k - s) {a} + minLeaves a (k - t) {a} := by
  obtain ⟨hP, -⟩ := minLeaves_main a k
  apply le_antisymm
  · exact le_iInf fun s => le_iInf fun t => le_iInf fun ⟨_, _, hst⟩ =>
      singleton_succ_le a (hP k le_rfl) hst
  · refine le_minLeaves_succ fun B C hB hC h => ?_
    unfold fitchOp at h
    split_ifs at h with hne
    · have haB : a ∈ B := (mem_inter.1 (h ▸ mem_singleton_self a)).1
      have haC : a ∈ C := (mem_inter.1 (h ▸ mem_singleton_self a)).2
      have hBpos := card_pos.2 ⟨a, haB⟩
      have hCpos := card_pos.2 ⟨a, haC⟩
      have hu := card_union_add_card_inter B C
      rw [h, card_singleton] at hu
      have hle := card_le_univ (B ∪ C)
      rw [hP k le_rfl B haB hB, hP k le_rfl C haC hC]
      refine iInf_le_of_le (min (#B - 1) k) (iInf_le_of_le (min (#C - 1) k)
        (iInf_le_of_le ⟨min_le_right _ _, min_le_right _ _, by omega⟩ (le_of_eq ?_)))
      congr 2 <;> omega
    · by_cases hB0 : B = ∅
      · rw [minLeaves_eq_top a (Or.inl hB0), top_add]
        exact le_top
      by_cases hC0 : C = ∅
      · rw [minLeaves_eq_top a (Or.inl hC0), add_top]
        exact le_top
      exfalso
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hB0
      obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 hC0
      have hxa : x = a := mem_singleton.1 (h ▸ mem_union_left C hx)
      have hya : y = a := mem_singleton.1 (h ▸ mem_union_right B hy)
      exact hne ⟨a, mem_inter.2 ⟨hxa ▸ hx, hya ▸ hy⟩⟩

private theorem singleton_le_of {a : S} {k s t : ℕ} (hs : s ≤ k) (ht : t ≤ k)
    (hst : s + t + 1 ≤ Fintype.card S) :
    minLeaves a (k + 1) {a} ≤ minLeaves a (k - s) {a} + minLeaves a (k - t) {a} := by
  rw [minLeaves_singleton_succ]
  exact iInf_le_of_le s (iInf_le_of_le t (iInf_le_of_le ⟨hs, ht, hst⟩ le_rfl))

private theorem le_singleton_of {a : S} {k : ℕ} {x : ℕ∞}
    (h : ∀ s t, s ≤ k → t ≤ k → s + t + 1 ≤ Fintype.card S →
      x ≤ minLeaves a (k - s) {a} + minLeaves a (k - t) {a}) : x ≤ minLeaves a (k + 1) {a} := by
  rw [minLeaves_singleton_succ]
  exact le_iInf fun s => le_iInf fun t => le_iInf fun ⟨hs, ht, hst⟩ => h s t hs ht hst

omit [Fintype S] in
private theorem singleton_mono [Finite S] (a : S) {i j : ℕ} (hij : i ≤ j) :
    minLeaves a i {a} ≤ minLeaves a j {a} :=
  le_of_step (minLeaves_main a j).2 hij le_rfl

omit [Fintype S] in
private theorem one_le_singleton (a : S) (k : ℕ) : 1 ≤ minLeaves a k {a} :=
  one_le_minLeaves (mem_singleton_self a)

/-- **Initial values of the leaves needed to fix a maximum parsimony root state.** Let $S$ be a
finite set of character states and $a \in S$. For $k \ge 0$ let $T_k$ be the fully bifurcating
rooted tree of height $k$, with $2^k$ leaves. For a character $\sigma$, a state for each leaf, let
$X_\rho(\sigma)$ be the root label of Fitch's bottom-up pass, which labels a leaf $\ell$ with
$\{\sigma(\ell)\}$ and a vertex whose children are labelled $B$ and $C$ with $B \cap C$ if this set
is nonempty and with $B \cup C$ otherwise. For $A \subseteq S$ let
$f^A_k \in \mathbb N \cup \{\infty\}$ be the minimum number of leaves in state $a$ over the
characters $\sigma$ with $X_\rho(\sigma) = A$, and $\infty$ if there is none, and let
$f_k = f^{\{a\}}_k$. Then $f_0 = 1$, and $f_k \ge 2$ for every $k \ge 1$. If $|S| = 2p$, then
$f_k = 2$ for $1 \le k \le p$, $f_{p+1} = 3$, and $f_k \le 4$ for $p + 1 < k \le 2p$. If
$|S| = 2p - 1$ with $p \ge 2$, then $f_{p+1} = 3$.

Source: L. Herbst and M. Fischer, Bull. Math. Biol. 79(12) (2017) 2865–2886 (not read), numbering of
arXiv:1702.01436v1 (the version read), Lemma 1 (ii) and (iii), Lemma 2 and Observation 1, the last
comparing $f_{p+1} = 3$ with the value $2 f_1 = 4$ that Conjecture 1 of Charleston and Steel
predicts for $|S| = 2p - 1$; the proofs are derived here. -/
theorem minLeaves_singleton_initial (a : S) :
    minLeaves a 0 {a} = 1 ∧ (∀ k, 1 ≤ k → 2 ≤ minLeaves a k {a}) ∧
      (∀ p, Fintype.card S = 2 * p →
        (∀ k, 1 ≤ k → k ≤ p → minLeaves a k {a} = 2) ∧ minLeaves a (p + 1) {a} = 3 ∧
          ∀ k, p + 1 < k → k ≤ 2 * p → minLeaves a k {a} ≤ 4) ∧
      ∀ p, 2 ≤ p → Fintype.card S = 2 * p - 1 → minLeaves a (p + 1) {a} = 3 := by
  have h0 := minLeaves_zero_singleton a
  have h2 : ∀ k, 1 ≤ k → 2 ≤ minLeaves a k {a} := by
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    refine le_singleton_of fun s t _ _ _ => ?_
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ _ := add_le_add (one_le_singleton a _) (one_le_singleton a _)
  refine ⟨h0, h2, fun p hp => ?_, fun p hp2 hp => ?_⟩
  swap
  · have hf2 : minLeaves a 2 {a} = 2 := by
      refine le_antisymm ?_ (h2 2 (by omega))
      calc minLeaves a (1 + 1) {a} ≤ minLeaves a (1 - 1) {a} + minLeaves a (1 - 1) {a} :=
            singleton_le_of le_rfl le_rfl (by omega)
        _ = 2 := by rw [Nat.sub_self, h0]; norm_num
    refine le_antisymm ?_ (le_singleton_of fun s t hs ht hst => ?_)
    · calc minLeaves a (p + 1) {a} ≤ minLeaves a (p - p) {a} + minLeaves a (p - (p - 2)) {a} :=
            singleton_le_of le_rfl (by omega) (by omega)
        _ = 3 := by
            rw [Nat.sub_self, show p - (p - 2) = 2 by omega, h0, hf2]
            norm_num
    · rcases Nat.lt_or_ge s p with hsp | hsp
      · calc (3 : ℕ∞) = 2 + 1 := by norm_num
          _ ≤ _ := add_le_add ((h2 (p - s) (by omega))) (one_le_singleton a _)
      · calc (3 : ℕ∞) = 1 + 2 := by norm_num
          _ ≤ _ := add_le_add (one_le_singleton a _) (h2 (p - t) (by omega))
  have hp1 : 1 ≤ p := by
    have := Fintype.card_pos_iff.2 ⟨a⟩
    omega
  have hle2 : ∀ k, 1 ≤ k → k ≤ p → minLeaves a k {a} = 2 := by
    intro k hk hkp
    refine le_antisymm ?_ (h2 k hk)
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    calc minLeaves a (k + 1) {a} ≤ minLeaves a (k - k) {a} + minLeaves a (k - k) {a} :=
          singleton_le_of le_rfl le_rfl (by omega)
      _ = 2 := by rw [Nat.sub_self, h0]; norm_num
  have hlep : ∀ k, k ≤ p → minLeaves a k {a} ≤ 2 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rw [h0]; norm_num
    · exact (hle2 k hpos hk).le
  refine ⟨hle2, le_antisymm ?_ ?_, fun k hk hk2 => ?_⟩
  · calc minLeaves a (p + 1) {a} ≤ minLeaves a (p - (p - 1)) {a} + minLeaves a (p - p) {a} :=
          singleton_le_of (by omega) le_rfl (by omega)
      _ = 3 := by
          rw [show p - (p - 1) = 1 by omega, Nat.sub_self, hle2 1 le_rfl hp1, h0]
          norm_num
  · refine le_singleton_of fun s t hs ht hst => ?_
    rcases Nat.lt_or_ge s p with hsp | hsp
    · calc (3 : ℕ∞) = 2 + 1 := by norm_num
        _ ≤ _ := add_le_add ((h2 (p - s) (by omega))) (one_le_singleton a _)
    · calc (3 : ℕ∞) = 1 + 2 := by norm_num
        _ ≤ _ := add_le_add (one_le_singleton a _) (h2 (p - t) (by omega))
  · obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    calc minLeaves a (k + 1) {a} ≤ minLeaves a (k - (k - p)) {a} + minLeaves a (k - (p - 1)) {a} :=
          singleton_le_of (by omega) (by omega) (by omega)
      _ ≤ 2 + 2 := add_le_add (hlep _ (by omega)) (hlep _ (by omega))
      _ = 4 := by norm_num

-- The recursion of Charleston and Steel at height `k` follows from the balanced inequality.
private theorem four_succ_of (a : S) (hS : Fintype.card S = 4) {k : ℕ} (hk : 3 ≤ k)
    (hD : minLeaves a (k - 1) {a} + minLeaves a (k - 2) {a} ≤
      minLeaves a k {a} + minLeaves a (k - 3) {a}) :
    minLeaves a (k + 1) {a} = minLeaves a (k - 1) {a} + minLeaves a (k - 2) {a} := by
  apply le_antisymm
  · exact singleton_le_of (by omega) (by omega) (by omega)
  · refine le_singleton_of fun s t hs ht hst => ?_
    rw [hS] at hst
    have m := fun i j (h : i ≤ j) => singleton_mono a (i := i) (j := j) h
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl
    · rw [Nat.sub_zero]
      exact hD.trans (add_le_add le_rfl (m (k - 3) (k - t) (by omega)))
    · exact add_le_add le_rfl (m (k - 2) (k - t) (by omega))
    · rw [add_comm (minLeaves a (k - 1) {a})]
      exact add_le_add le_rfl (m (k - 1) (k - t) (by omega))
    · obtain rfl : t = 0 := by omega
      rw [Nat.sub_zero, add_comm (minLeaves a (k - 3) {a})]
      exact hD

-- The leaves needed for `{a}`, read from a table of values that satisfies the recursion.
private theorem singleton_eq_table (a : S) (L : List ℕ) (K : ℕ) (h0 : L.getD 0 0 = 1)
    (hlow : ∀ k < K, ∀ s ≤ k, ∀ t ≤ k, s + t + 1 ≤ Fintype.card S →
      L.getD (k + 1) 0 ≤ L.getD (k - s) 0 + L.getD (k - t) 0)
    (hupp : ∀ k < K, ∃ s ≤ k, ∃ t ≤ k, s + t + 1 ≤ Fintype.card S ∧
      L.getD (k + 1) 0 = L.getD (k - s) 0 + L.getD (k - t) 0) :
    ∀ k ≤ K, minLeaves a k {a} = L.getD k 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases k with _ | k
    · rw [minLeaves_zero_singleton, h0]
      rfl
    · apply le_antisymm
      · obtain ⟨s, hs, t, ht, hst, he⟩ := hupp k (by omega)
        calc minLeaves a (k + 1) {a} ≤ minLeaves a (k - s) {a} + minLeaves a (k - t) {a} :=
              singleton_le_of hs ht hst
          _ = L.getD (k + 1) 0 := by
              rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega), he]
              push_cast
              rfl
      · refine le_singleton_of fun s t hs ht hst => ?_
        rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
        exact_mod_cast hlow k (by omega) s hs t ht hst

/-- **The Charleston–Steel recursion for two and four character states.** Let $S$ be a finite set of
character states and $a \in S$. For $k \ge 0$ let $T_k$ be the fully bifurcating rooted tree of
height $k$, with $2^k$ leaves. For a character $\sigma$, a state for each leaf, let $X_\rho(\sigma)$
be the root label of Fitch's bottom-up pass, which labels a leaf $\ell$ with $\{\sigma(\ell)\}$ and
a vertex whose children are labelled $B$ and $C$ with $B \cap C$ if this set is nonempty and with
$B \cup C$ otherwise. For $A \subseteq S$ let $f^A_k \in \mathbb N \cup \{\infty\}$ be the minimum
number of leaves in state $a$ over the characters $\sigma$ with $X_\rho(\sigma) = A$, and $\infty$
if there is none, and let $f_k = f^{\{a\}}_k$. If $|S| = 2$, then $f_{k+1} = f_k + f_{k-1}$ for
every $k \ge 1$. If $|S| = 4$, then $f_{k+1} = f_{k-1} + f_{k-2}$ for every $k \ge 4$.

Source: L. Herbst and M. Fischer, Bull. Math. Biol. 79(12) (2017) 2865–2886 (not read), numbering of
arXiv:1702.01436v1 (the version read), Main Theorem 2, which states $f_{k+1} = f_{k-p+1} + f_{k-p}$
for every even number $r = 2p$ of states and every $k \ge r$, the case $r = 2$ being the recursion
of the Fibonacci numbers found by Steel and Charleston (1995) (not read); the statement for $r = 2$
and $k = 1$ and the proofs are derived here. -/
theorem minLeaves_singleton_two_four (a : S) :
    (Fintype.card S = 2 → ∀ k, 1 ≤ k →
      minLeaves a (k + 1) {a} = minLeaves a k {a} + minLeaves a (k - 1) {a}) ∧
    (Fintype.card S = 4 → ∀ k, 4 ≤ k →
      minLeaves a (k + 1) {a} = minLeaves a (k - 1) {a} + minLeaves a (k - 2) {a}) := by
  have m := fun i j (h : i ≤ j) => singleton_mono a (i := i) (j := j) h
  refine ⟨fun hS k hk => le_antisymm ?_ ?_, fun hS => ?_⟩
  · simpa using singleton_le_of (a := a) (k := k) (s := 0) (t := 1) (by omega) (by omega)
      (by omega)
  · refine le_singleton_of fun s t hs ht hst => ?_
    rw [hS] at hst
    rcases (by omega : s = 0 ∧ t = 0 ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Nat.sub_zero]
      exact add_le_add le_rfl (m (k - 1) k (by omega))
    · rw [Nat.sub_zero]
    · rw [Nat.sub_zero, add_comm]
  · have hv := singleton_eq_table a [1, 2, 2, 3, 4, 5] 5 rfl (by rw [hS]; decide)
      (by rw [hS]; decide)
    -- the balanced inequality, from height 4 on
    have hD : ∀ n, minLeaves a (n + 4 - 1) {a} + minLeaves a (n + 4 - 2) {a} ≤
        minLeaves a (n + 4) {a} + minLeaves a (n + 4 - 3) {a} := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rcases n with _ | _ | n
        · rw [hv 3 (by omega), hv 2 (by omega), hv 4 (by omega), hv 1 (by omega)]
          decide
        · rw [hv 4 (by omega), hv 3 (by omega), hv 5 (by omega), hv 2 (by omega)]
          decide
        · have h1 := four_succ_of a hS (k := n + 5) (by omega) (ih (n + 1) (by omega))
          have h2 := four_succ_of a hS (k := n + 4) (by omega) (ih n (by omega))
          rw [show n + 2 + 4 = n + 5 + 1 by omega, h1,
            show n + 2 + 4 - 1 = n + 4 + 1 by omega, h2]
          simp only [show n + 4 - 1 = n + 3 by omega, show n + 4 - 2 = n + 2 by omega,
            show n + 5 - 1 = n + 4 by omega, show n + 5 - 2 = n + 3 by omega,
            show n + 2 + 4 - 2 = n + 4 by omega, show n + 2 + 4 - 3 = n + 3 by omega]
          calc minLeaves a (n + 3) {a} + minLeaves a (n + 2) {a} + minLeaves a (n + 4) {a}
              = minLeaves a (n + 4) {a} + minLeaves a (n + 3) {a} + minLeaves a (n + 2) {a} := by
                ac_rfl
            _ ≤ minLeaves a (n + 4) {a} + minLeaves a (n + 3) {a} + minLeaves a (n + 3) {a} :=
                add_le_add le_rfl (m _ _ (by omega))
    intro k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 4 := ⟨k - 4, by omega⟩
    exact four_succ_of a hS (by omega) (hD n)

/-- **Exact values of the leaves needed to fix a root state for 6, 8, 10 and 20 states.** Let $S$ be
a finite set of character states and $a \in S$. For $k \ge 0$ let $T_k$ be the fully bifurcating
rooted tree of height $k$, with $2^k$ leaves. For a character $\sigma$, a state for each leaf, let
$X_\rho(\sigma)$ be the root label of Fitch's bottom-up pass, which labels a leaf $\ell$ with
$\{\sigma(\ell)\}$ and a vertex whose children are labelled $B$ and $C$ with $B \cap C$ if this set
is nonempty and with $B \cup C$ otherwise. For $A \subseteq S$ let
$f^A_k \in \mathbb N \cup \{\infty\}$ be the minimum number of leaves in state $a$ over the
characters $\sigma$ with $X_\rho(\sigma) = A$, and $\infty$ if there is none, and let
$f_k = f^{\{a\}}_k$. If $|S| = 6$, then $f_5 = 3$. If $|S| = 8$, then $f_6 = 3$ and $f_7 = 4$. If
$|S| = 10$, then $f_{12} = 5$, $f_7 = 3$ and $f_6 = 3$. If $|S| = 20$, then $f_{22} = 5$,
$f_{12} = 3$ and $f_{11} = 3$.

Source: L. Herbst and M. Fischer, Bull. Math. Biol. 79(12) (2017) 2865–2886 (not read), numbering of
arXiv:1702.01436v1 (the version read), Section 2.4, after Lemma 2, which states the values for six
and eight states without their calculation; the values for ten and twenty states and the proofs are
derived here. -/
theorem minLeaves_singleton_values (a : S) :
    (Fintype.card S = 6 → minLeaves a 5 {a} = 3) ∧
    (Fintype.card S = 8 → minLeaves a 6 {a} = 3 ∧ minLeaves a 7 {a} = 4) ∧
    (Fintype.card S = 10 →
      minLeaves a 12 {a} = 5 ∧ minLeaves a 7 {a} = 3 ∧ minLeaves a 6 {a} = 3) ∧
    (Fintype.card S = 20 →
      minLeaves a 22 {a} = 5 ∧ minLeaves a 12 {a} = 3 ∧ minLeaves a 11 {a} = 3) := by
  refine ⟨fun hS => ?_, fun hS => ?_, fun hS => ?_, fun hS => ?_⟩
  · have hv := singleton_eq_table a [1, 2, 2, 2, 3, 3] 5 rfl (by rw [hS]; decide)
      (by rw [hS]; decide)
    exact hv 5 le_rfl
  · have hv := singleton_eq_table a [1, 2, 2, 2, 2, 3, 3, 4] 7 rfl (by rw [hS]; decide)
      (by rw [hS]; decide)
    exact ⟨hv 6 (by omega), hv 7 le_rfl⟩
  · have hv := singleton_eq_table a [1, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 5, 5] 12 rfl
      (by rw [hS]; decide) (by rw [hS]; decide)
    exact ⟨hv 12 le_rfl, hv 7 (by omega), hv 6 (by omega)⟩
  · have hv := singleton_eq_table a
      [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5] 22 rfl
      (by rw [hS]; decide) (by rw [hS]; decide)
    exact ⟨hv 22 le_rfl, hv 12 (by omega), hv 11 (by omega)⟩

private theorem singleton_le_of_card_le {S' : Type*} [DecidableEq S'] [Fintype S'] (a : S)
    (a' : S') (hr : Fintype.card S' ≤ Fintype.card S) (j : ℕ) :
    minLeaves a j {a} ≤ minLeaves a' j {a'} := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | j
    · rw [minLeaves_zero_singleton, minLeaves_zero_singleton]
    · refine le_singleton_of fun s t hs ht hst => ?_
      exact (singleton_le_of hs ht (hst.trans hr)).trans
        (add_le_add (ih _ (by omega)) (ih _ (by omega)))

/-- **More character states need no more leaves for a Fitch root set.** Let $S$ and $S'$ be finite
sets of character states with $|S'| \le |S|$, $a \in S$ and $a' \in S'$. For $k \ge 0$ let $T_k$ be
the fully bifurcating rooted tree of height $k$, with $2^k$ leaves. For a character $\sigma$, a
state for each leaf, let $X_\rho(\sigma)$ be the root label of Fitch's bottom-up pass, which labels
a leaf $\ell$ with $\{\sigma(\ell)\}$ and a vertex whose children are labelled $B$ and $C$ with
$B \cap C$ if this set is nonempty and with $B \cup C$ otherwise. For $A \subseteq S$ let $f^A_k$ be
the minimum number of leaves in state $a$ over the characters with states in $S$ and
$X_\rho(\sigma) = A$, and for $A' \subseteq S'$ let $g^{A'}_k$ be the minimum number of leaves in
state $a'$ over the characters with states in $S'$ and $X_\rho(\sigma) = A'$, each in
$\mathbb N \cup \{\infty\}$ and $\infty$ if there is no such character. Then for every $k \ge 0$ and
all $A \subseteq S$ and $A' \subseteq S'$ with $a \in A$, $a' \in A'$ and $|A| = |A'| \le 2^k$,
$f^A_k \le g^{A'}_k$.

Source: L. Herbst and M. Fischer, Bull. Math. Biol. 79(12) (2017) 2865–2886 (not read), numbering of
arXiv:1702.01436v1 (the version read), Theorem 4, for $2 \le |S'| \le |S|$, heights $k \ge 1$ and
the same set $A = A'$ of states in both; the statement for $k = 0$ and for two sets of states, and
the proof, are derived here. -/
theorem minLeaves_le_of_card_le_card {S' : Type*} [DecidableEq S'] [Fintype S'] (a : S)
    (a' : S') (hr : Fintype.card S' ≤ Fintype.card S) (k : ℕ) {A : Finset S} {A' : Finset S'}
    (ha : a ∈ A) (ha' : a' ∈ A') (hAA' : #A = #A') (hA : #A ≤ 2 ^ k) :
    minLeaves a k A ≤ minLeaves a' k A' := by
  rw [(minLeaves_main a k).1 k le_rfl A ha hA, (minLeaves_main a' k).1 k le_rfl A' ha' (hAA' ▸ hA),
    hAA']
  exact singleton_le_of_card_le a a' hr _

/-- **On a full binary tree, Fitch's root set is the set of maximum parsimony root states.** Let $S$
be a finite set of character states. For $k \ge 0$ let $T_k$ be the fully bifurcating rooted tree of
height $k$, with $2^k$ leaves, and let $\sigma$ be a character, a state for each leaf. Let
$X_\rho(\sigma)$ be the root label of Fitch's bottom-up pass, which labels a leaf $\ell$ with
$\{\sigma(\ell)\}$ and a vertex whose children are labelled $B$ and $C$ with $B \cap C$ if this set
is nonempty and with $B \cup C$ otherwise. For a state $s$ let $c_\sigma(s)$ be the least number of
edges of $T_k$ whose two ends carry different states, over the assignments of states to the vertices
of $T_k$ that give each leaf $\ell$ the state $\sigma(\ell)$ and the root the state $s$. Then
$X_\rho(\sigma)$ is the set of states $s$ with $c_\sigma(s) \le c_\sigma(s')$ for every state $s'$.

Source: L. Herbst and M. Fischer, Bull. Math. Biol. 79(12) (2017) 2865–2886 (not read), numbering of
arXiv:1702.01436v1 (the version read), Section 1.1, which states it citing Fitch (1971) (not read);
the proof is derived here. -/
theorem fitch_fullTree_eq_optimal (k : ℕ) (σ : (Fin k → Bool) → S) :
    (fitch σ (fullTree k)).1 =
      univ.filter fun s => ∀ s', sankoff σ (fullTree k) s ≤ sankoff σ (fullTree k) s' := by
  rw [fitch_set_eq σ _ (isUnitCost_fullTree k)]
  ext s
  simp only [mem_filter, mem_univ, true_and]
  rw [fitch_score_eq σ _ (isUnitCost_fullTree k)]
  constructor
  · intro h s'
    rw [h]
    exact Finset.inf_le (mem_univ s')
  · intro h
    exact le_antisymm (Finset.le_inf fun s' _ => h s') (Finset.inf_le (mem_univ s))

end Domains.Biology.Phylogenetics.ParsimonyRootStateLeaves
