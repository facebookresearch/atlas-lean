/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Adaptive ordered comparisons for numerical approximation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, oracle queries and numerical approximation, pp. 24–25. Vadhan asks for approximation from
oracle queries. This hidden-threshold query model and its exact finite answer-cover
characterization are proved here.
-/

@[expose] public section
namespace MathlibExt.Complexity.OrderedThresholdQueryCover
open Finset

/-- **Achievable threshold-query accuracy.** A hidden ordered position belongs to
$S$. A leaf returns a real value accurate within $e$ at each remaining position. A query at
$c$ splits the positions on whether they are below $c$, with separate continuations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, oracle queries and numerical approximation, pp. 24–25. Vadhan studies numerical oracle
approximation. This prefix-comparison model is defined here. -/
inductive Tree (v : ℕ → ℝ) (e : ℝ) : ℕ → Finset ℕ → Prop
  | leaf {S} (z : ℝ) (good : ∀ i ∈ S,|v i-z|≤e) : Tree v e 0 S
  | cut {d S} (c : ℕ) (left : Tree v e d (S.filter (· < c)))
      (right : Tree v e d (S.filter (c ≤ ·))) : Tree v e (d+1) S

/-- **An ordered cover of the answer grid.** Assign candidate positions to at most
$m$ consecutive blocks, allowing empty blocks. The answers in each block fit an interval of
radius $e$ around its own reported center. For nondecreasing answers these are blocks of the
ordered numerical grid, with repeated values permitted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, oracle queries and numerical approximation, pp. 24–25. Vadhan poses approximation with an
additive tolerance. This ordered certificate is defined here. -/
def Grid (v : ℕ → ℝ) (e : ℝ) (S : Finset ℕ) (m : ℕ) :=
  ∃ g : ℕ → ℕ,∃ z : ℕ → ℝ,(∀ i ∈ S,g i < m ∧ |v i-z (g i)|≤e) ∧
    ∀ i ∈ S,∀ j ∈ S,i ≤ j → g i ≤ g j

private theorem splitPoint (S : Finset ℕ) (g : ℕ → ℕ)
    (mono : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → g i ≤ g j) (m : ℕ) :
    ∃ c : ℕ,∀ i ∈ S,c ≤ i ↔ m ≤ g i := by
  classical
  let R := S.filter (fun i ↦ m ≤ g i)
  by_cases occ : R.Nonempty
  · refine ⟨R.min' occ,?_⟩; intro i hi; have r := mem_filter.mp (min'_mem R occ)
    exact ⟨fun h ↦ r.2.trans (mono _ r.1 i hi h),fun h ↦ min'_le R i (mem_filter.mpr ⟨hi,h⟩)⟩
  · refine ⟨S.sup id+1,?_⟩; intro i hi; have l : i ≤ S.sup id := le_sup (f := id) hi
    have no : ¬m ≤ g i := fun h ↦ occ ⟨i,mem_filter.mpr ⟨hi,h⟩⟩; omega

/-- **Exact value of adaptivity for ordered cutoff queries.** For finitely many
possible hidden positions with prescribed numerical answers, worst error at most $e$ with
$k$ adaptive prefix comparisons is equivalent to a cover by $2^k$ consecutive blocks of
radius $e$. A preselected bank of $k$ cutoffs instead permits exactly $k+1$ such blocks.
The number of cutoffs passed encodes the observed answers to a fixed bank, since the passed
cutoffs form a prefix after sorting. No spacing or positivity assumption on the answers is
needed, and a cut may be unused on a branch.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, oracle queries and numerical approximation, pp. 24–25. Vadhan asks for numerical
approximation from oracle queries. Both exact cover criteria for this ordered comparison model
are proved here. -/
theorem capacity (v : ℕ → ℝ) (e : ℝ) (S : Finset ℕ) (k : ℕ) :
    (Tree v e k S ↔ Grid v e S (2^k)) ∧
      ((∃ c : ℕ → ℕ,∃ z : ℕ → ℝ,∀ i ∈ S,|v i-z ((range k).filter (fun j ↦ c j ≤ i)).card|≤e) ↔
        Grid v e S (k+1)) := by
  classical
  have recu d (T : Finset ℕ) : Tree v e d T ↔ Grid v e T (2^d) := by
    induction d generalizing T with
    | zero =>
      constructor
      · rintro ⟨z,ok⟩; exact ⟨fun _ ↦ 0,fun _ ↦ z,fun i hi ↦ ⟨by norm_num,ok _ hi⟩,by intros; rfl⟩
      · rintro ⟨g,z,ok,_⟩; refine .leaf (z 0) ?_; intro i hi
        obtain ⟨lt,good⟩ := ok _ hi; have zero : g i=0 := by simpa using lt
        simpa [zero] using good
    | succ d ih =>
      let m := 2^d; have two : 2^(d+1)=m+m := by dsimp [m]; omega
      constructor
      · intro tree; cases tree
        rename_i c lt rt
        obtain ⟨a,A,left,ml⟩ := (ih _).mp lt
        obtain ⟨b,B,right,mr⟩ := (ih _).mp rt
        let g := fun i ↦ if i < c then a i else m+b i
        let z := fun j ↦ if j < m then A j else B (j-m)
        refine ⟨g,z,?_,?_⟩
        · intro i hi; by_cases l : i < c
          · obtain ⟨bound,hit⟩ := left i (mem_filter.mpr ⟨hi,l⟩)
            change a i < m at bound
            simp only [g,ite_eq_left l,z,ite_eq_left bound,two]; exact ⟨by omega,hit⟩
          · obtain ⟨bound,hit⟩ := right i (mem_filter.mpr ⟨hi,le_of_not_gt l⟩)
            change b i < m at bound
            simp only [g,ite_eq_right l,z,show ¬m+b i < m by omega,ite_false,
              Nat.add_sub_cancel_left,two]
            exact ⟨by omega,hit⟩
        · intro i hi j hj ij; by_cases l : i < c <;> by_cases r : j < c
          · simpa [g,l,r] using ml i (mem_filter.mpr ⟨hi,l⟩) j (mem_filter.mpr ⟨hj,r⟩) ij
          · have bound : a i < m := (left i (mem_filter.mpr ⟨hi,l⟩)).1; simp [g,l,r]; omega
          · omega
          · simpa [g,l,r] using mr i (mem_filter.mpr ⟨hi,le_of_not_gt l⟩)
              j (mem_filter.mpr ⟨hj,le_of_not_gt r⟩) ij
      · rintro ⟨g,z,ok,mono⟩; obtain ⟨c,threshold⟩ := splitPoint T g mono m
        apply Tree.cut c
        · apply (ih _).mpr
          refine ⟨g,z,?_,fun i hi j hj ↦ mono i (mem_filter.mp hi).1 j (mem_filter.mp hj).1⟩
          intro i h; obtain ⟨hi,l⟩ := mem_filter.mp h
          exact ⟨lt_of_not_ge (fun bad ↦ l.not_ge ((threshold _ hi).mpr bad)),(ok _ hi).2⟩
        · apply (ih _).mpr
          refine ⟨fun i ↦ g i-m,fun a ↦ z (m+a),?_,fun i hi j hj ij ↦
            Nat.sub_le_sub_right (mono i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ij) m⟩
          intro i h; obtain ⟨hi,l⟩ := mem_filter.mp h; have ge := (threshold _ hi).mp l
          obtain ⟨lt,hit⟩ := ok _ hi
          rw [two] at lt; change g i-m < m ∧ _
          exact ⟨by omega,by simpa [Nat.add_sub_of_le ge] using hit⟩
  refine ⟨recu _ _,?_⟩; constructor
  · rintro ⟨c,z,close⟩; let g := fun i ↦ ((range k).filter (fun j ↦ c j ≤ i)).card
    refine ⟨g,z,fun i hi ↦ ⟨?_,close _ hi⟩,?_⟩
    · have l := card_le_card (filter_subset (fun j ↦ c j ≤ i) (range k))
      simpa [g] using Nat.lt_succ_of_le l
    · intro i _ j _ ij
      exact card_le_card (fun t ht ↦
        mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2.trans ij⟩)
  · rintro ⟨g,z,ok,mono⟩; let c := fun j ↦ (splitPoint S g mono (j+1)).choose
    refine ⟨c,z,?_⟩; intro i hi; have sz := (ok i hi).1
    have eq : (range k).filter (fun j ↦ c j ≤ i)=range (g i) := by
      ext j; simp only [mem_filter,mem_range,(splitPoint S g mono (j+1)).choose_spec i hi,c]; omega
    simpa only [eq,card_range] using (ok i hi).2

end MathlibExt.Complexity.OrderedThresholdQueryCover
