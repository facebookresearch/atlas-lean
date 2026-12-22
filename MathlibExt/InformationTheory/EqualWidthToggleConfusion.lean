/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Width and separation of two equal-window inversions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2 and error models, pp. 132–134. Vadhan measures the fraction of coordinates
where words disagree. The equal-window toggle channel and its width-separation ambiguity are
proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.EqualWidthToggleConfusion
open Finset

/-- **Disagreements needed for two equal-width toggles to have the same report.**
The earlier window begins at $a$ and the second begins $s$ slots later. A position must
differ between the source words precisely when exactly one of the windows toggles it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2 and error models, pp. 132–134. Vadhan measures the fraction of coordinates
where words disagree. The two-window disagreement mask is defined here. -/
def mask (a s w : ℕ) :=
  let U := Ico a (a+w); let V := Ico (a+s) (a+s+w); (U\V)∪(V\U)

private def strips (a s w : ℕ) := Ico a (a+min s w) ∪ Ico (a+max s w) (a+s+w)

private theorem shape (a s w : ℕ) : mask a s w=strips a s w := by
  ext i; simp only [mask,strips,mem_union,mem_sdiff,mem_Ico]; omega

private theorem size (a s w : ℕ) : (mask a s w).card=2*min s w := by
  rw [shape]; unfold strips; rw [card_union_of_disjoint]; · simp only [Nat.card_Ico]; omega
  apply disjoint_left.mpr; intro i u v; simp only [mem_Ico] at u v; omega

/-- **The earlier start and unordered width-separation pair are exactly the invariants.**
Assume positive widths and strictly separated starts, with no clipping at the right end.
Two binary words give identical bit reports after their respective toggles exactly on the
stated disagreement condition. The disagreement set from two such experiments is the
same iff their earlier starts agree and their widths and separations agree up to exchange.
This includes touching and overlapping windows as well as a gap between the windows.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2 and error models, pp. 132–134. Vadhan defines Hamming disagreement. The
equal-width inversion test and its two possible geometric interpretations are derived here. -/
theorem classify (a s w b t v : ℕ) (ps : 0 < s) (pw : 0 < w) (pt : 0 < t) (pv : 0 < v) :
    let toggle := fun (x : ℕ → Bool) h k i ↦ if h ≤ i ∧ i<h+k then !(x i) else x i
    (∀ x y : ℕ → Bool,(toggle x a w=toggle y (a+s) w ↔ ∀ i,(x i≠y i ↔ i∈mask a s w))) ∧
      (mask a s w=mask b t v ↔ a=b ∧ ((s=t ∧ w=v) ∨ (s=v ∧ w=t))) := by
  intro toggle
  have inside A S W i : i∈mask A S W ↔
      (A ≤ i ∧ i<A+min S W) ∨ (A+max S W ≤ i ∧ i<A+S+W) := by rw [shape]; simp [strips]
  have endpoints A S W (hS : 0 < S) (hW : 0 < W) :
      A∈mask A S W ∧ A+S+W-1∈mask A S W := by constructor <;> rw [inside] <;> omega
  refine ⟨?_,?_⟩
  · intro x y; rw [funext_iff]; apply forall_congr'; intro i
    dsimp [toggle]; simp only [mask,mem_union,mem_sdiff,mem_Ico]; split_ifs <;>
      cases x i <;> cases y i <;> simp_all
  · constructor
    · intro eq; have h₀ := endpoints a s w ps pw; have h₁ := endpoints b t v pt pv
      have e₀ := h₀; have e₁ := h₁; rw [eq] at e₀; rw [← eq] at e₁
      simp only [inside] at e₀ e₁
      have sizes := congrArg Finset.card eq; rw [size,size] at sizes; omega
    · rintro ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩; · rfl
      rw [shape,shape]; simp [strips,min_comm,max_comm,add_comm,add_left_comm]

end MathlibExt.InformationTheory.EqualWidthToggleConfusion
