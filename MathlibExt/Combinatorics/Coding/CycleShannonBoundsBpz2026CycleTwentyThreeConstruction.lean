/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ShannonBounds/BaseC23CosetData.lean` (shannon-capacity-lean,
https://github.com/spectra-research/shannon-capacity-lean, revision
`aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65`): the coordinatewise interval expansion.
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/

module

public import MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleTwentyOneConstruction
import MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleTwentyThreeAlphabet
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# A code and capacity lower bound for the twenty-three-cycle

Expanding the letters of an independent four-dimensional code for the 21-cycle gives 16501
words for the 23-cycle. Taking 512 independent blocks and then a subset attains the natural
part of the code coordinate in the final BPZ profile. Its 2048th root bounds the Shannon
capacity of the 23-cycle from below. This does not construct BPZ's valid tuple.

## References

* Pjotr Buys, Sven Polak and Jeroen Zuiddam, *Lean-verified lower bounds for the Shannon capacity
  of odd cycles*, arXiv:2607.29681v1 (2026), §2, Theorem 1 (p. 1, the profile product), and §3,
  “The cycle $C_{23}$” (p. 3, the profile, squaring schedule, and resulting rate; see also
  Table 1, p. 2).
* Yu Gao, *A Recursive Construction Improving the Lower Bound on the Shannon Capacity of $C_7$*,
  arXiv:2607.27869 (2026), Lemma 4 (p. 3), for the profile product used by BPZ.
* The BPZ authors' accompanying Lean formalization, revision
  `aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65` of
  https://github.com/spectra-research/shannon-capacity-lean, `ShannonBounds/BaseC23CosetData.lean`,
  for the coordinatewise interval expansion.
* The block product and trimming argument generalizes `bpz2026CycleTwentyOneConstruction` in
  `MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleTwentyOneConstruction`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted

open MathlibExt.Combinatorics.Coding.CycleGraphCode

/-- **Buys–Polak–Zuiddam one-block profile for the 23-cycle.** This is the Buys–Polak–Zuiddam
(BPZ) profile whose code, pairs, auxiliary and neutral coordinates are $16466$, $30$,
$16466$ and $16323$.

Only these four integers are recorded, not BPZ's four-dimensional construction behind them.

Source: BPZ, arXiv:2607.29681, twenty-three-cycle construction. -/
def bpzC23Pi1 : BPZProfile := ⟨16466, 30, 16466, 16323⟩
/-- **Buys–Polak–Zuiddam 512-block profile for the 23-cycle.** Let $p_0$ be the one-block
23-cycle profile, whose code, pairs, auxiliary and neutral coordinates are $16466$, $30$,
$16466$ and $16323$, and let $p_{j+1} = p_j \star p_j$, where $\star$ is the
Buys–Polak–Zuiddam (BPZ) profile product. This profile is $p_9$, the result of squaring
$p_0$ nine times.

Source: BPZ, arXiv:2607.29681, twenty-three-cycle construction. -/
def bpzC23Pi512 : BPZProfile := bpzProfileSquareIter 9 bpzC23Pi1

private def liftLetter (a : ZMod 21) : Finset (ZMod 23) :=
  Finset.univ.filter fun b => bpzC23Project b = a

private def liftWord (w : Fin 4 → ZMod 21) : Finset (Fin 4 → ZMod 23) :=
  Fintype.piFinset fun i => liftLetter (w i)

private theorem mem_liftWord {a : Fin 4 → ZMod 21} {b : Fin 4 → ZMod 23} :
    b ∈ liftWord a ↔ ∀ i, bpzC23Project (b i) = a i := by
  simp [liftWord, liftLetter, Fintype.mem_piFinset]

private abbrev Near (x : ZMod 21) : Prop := x = -1 ∨ x = 0 ∨ x = 1

private theorem project_succ : ∀ b : ZMod 23,
    Near (bpzC23Project (b + 1) - bpzC23Project b) ∧
      Near (bpzC23Project b - bpzC23Project (b + 1)) ∧
      bpzC23Project (b + 1) ≠ bpzC23Project b := by
  decide +kernel

-- Confusability projects to the smaller cycle and reduces to equality within a fiber.
private theorem project_confusable (a b : ZMod 23) (h : a - b = -1 ∨ a - b = 0 ∨ a - b = 1) :
    Near (bpzC23Project a - bpzC23Project b) ∧ (bpzC23Project a = bpzC23Project b → a = b) := by
  rcases h with h | h | h
  · have h' : b - a = 1 := by rw [← neg_sub, h, neg_neg]
    have he : b = a + 1 := (sub_eq_iff_eq_add.mp h').trans (add_comm _ _)
    subst b
    exact ⟨(project_succ a).2.1, fun hEq => ((project_succ a).2.2 hEq.symm).elim⟩
  · have he := sub_eq_zero.mp h
    subst b
    simp [Near]
  · have he : a = b + 1 := (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
    subst a
    exact ⟨(project_succ b).1, fun hEq => ((project_succ b).2.2 hEq).elim⟩

private theorem liftWord_biUnion_isCycleCode (C : Finset (Fin 4 → ZMod 21))
    (hC : IsCycleCode 21 C) : IsCycleCode 23 (C.biUnion liftWord) := by
  apply isCycleCode_iff_eq_of_confusable.mpr
  intro a ha b hb h
  obtain ⟨x, hx, hax⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨y, hy, hby⟩ := Finset.mem_biUnion.mp hb
  have hxy := (isCycleCode_iff_eq_of_confusable.mp hC) x hx y hy fun i => by
    simpa only [mem_liftWord.mp hax i, mem_liftWord.mp hby i] using
      (project_confusable _ _ (h i)).1
  subst y
  funext i
  exact (project_confusable _ _ (h i)).2
    ((mem_liftWord.mp hax i).trans (mem_liftWord.mp hby i).symm)

private theorem liftLetter_card (a : ZMod 21) :
    (liftLetter a).card = if a = 0 ∨ a = 20 then 2 else 1 := by
  revert a
  decide +kernel

private theorem card_biUnion_liftWord (C : Finset (Fin 4 → ZMod 21)) :
    (C.biUnion liftWord).card = ∑ w ∈ C, ∏ i : Fin 4, if w i = 0 ∨ w i = 20 then 2 else 1 := by
  have hdisjoint : (C : Set (Fin 4 → ZMod 21)).PairwiseDisjoint liftWord := by
    intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun {w} hx hy => hxy (funext fun i => ?_)
    exact (mem_liftWord.mp hx i).symm.trans (mem_liftWord.mp hy i)
  rw [Finset.card_biUnion hdisjoint]
  simp only [liftWord, Fintype.card_piFinset, liftLetter_card]

-- Repeat an independent code in disjoint blocks, then trim to the desired size.
private theorem exists_cycleCode_card_of_le_pow {q n k M : ℕ}
    (B : Finset (Fin n → ZMod q)) (hB : IsCycleCode q B) (hM : M ≤ B.card ^ k) :
    ∃ A : Finset (Fin (k * n) → ZMod q), IsCycleCode q A ∧ A.card = M := by
  classical
  let : Fintype (Fin k → {w // w ∈ B}) := Fintype.ofFinite _
  let flatten (f : Fin k → {w // w ∈ B}) (i : Fin (k * n)) : ZMod q :=
    let p := finProdFinEquiv.symm i
    (f p.1).1 p.2
  have hsep (f g : Fin k → {w // w ∈ B})
      (h : ∀ i, flatten f i - flatten g i = -1 ∨ flatten f i - flatten g i = 0 ∨
        flatten f i - flatten g i = 1) : f = g := by
    funext b
    apply Subtype.ext
    apply (isCycleCode_iff_eq_of_confusable.mp hB) _ (f b).2 _ (g b).2
    intro j
    simpa only [flatten, Equiv.symm_apply_apply] using h (finProdFinEquiv (b, j))
  have hinj : Function.Injective flatten := by
    intro f g h
    exact hsep f g (fun i => Or.inr (Or.inl (sub_eq_zero.mpr (congrFun h i))))
  let P := Finset.univ.image flatten
  have hcard : P.card = B.card ^ k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_eq_nat_card,
      Nat.card_fun, Nat.card_eq_finsetCard, Nat.card_fin]
  obtain ⟨A, hA, hcardA⟩ := Finset.exists_subset_card_eq (hcard ▸ hM)
  refine ⟨A, isCycleCode_iff_eq_of_confusable.mpr ?_, hcardA⟩
  intro a ha b hb hab
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp (hA ha)
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp (hA hb)
  exact congrArg flatten (hsep f g hab)

/-- **Buys–Polak–Zuiddam code for the 23-cycle in length 2048.** Let $c$ be the code coordinate
of BPZ's final twenty-three-cycle profile after nine squarings, and let $M = \max(c, 0)$. There
is a finite set of words of length $2048$ over $\mathbb{Z}/23\mathbb{Z}$ that is an independent
code for the $23$-cycle and has exactly $M$ elements.

Source: BPZ, arXiv:2607.29681, twenty-three-cycle construction in dimension 2048. -/
theorem bpz2026CycleTwentyThreeConstruction :
  ∃ A : Finset (Fin 2048 → ZMod 23), IsCycleCode 23 A ∧ A.card = bpzC23Pi512.code.toNat := by
  obtain ⟨C, hC, hcount⟩ := bpzC21_exists_code_boundary_weight
  apply exists_cycleCode_card_of_le_pow (k := 512) (C.biUnion liftWord)
    (liftWord_biUnion_isCycleCode C hC)
  rw [card_biUnion_liftWord, hcount]
  decide +kernel

/-- **Buys–Polak–Zuiddam lower bound for the capacity of the 23-cycle.** Let $c$ be the code
coordinate of BPZ's final twenty-three-cycle profile after nine squarings, and let
$M = \max(c, 0)$. Then $M^{1/2048}$ is at most the Shannon capacity of the $23$-cycle, as an
inequality in $[0, \infty]$.

Source: BPZ, arXiv:2607.29681, exact twenty-three-cycle root rate. -/
theorem bpz2026CycleTwentyThreeLowerBound :
    ENNReal.rpow (bpzC23Pi512.code.toNat : ENNReal) ((2048 : ℝ)⁻¹) ≤ shannonCapacityCycle 23 :=
  cycleConstruction_implies_lowerBound 23 2048 _ (by decide) bpz2026CycleTwentyThreeConstruction

end MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted
