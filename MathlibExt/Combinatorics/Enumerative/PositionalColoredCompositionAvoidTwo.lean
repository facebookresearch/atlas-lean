/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.PositionalColoredCompositions
import Mathlib.Data.Fintype.Sigma

/-!
# Compositions avoiding color 2

Scan from left to right, tracking the parity of the next output position. In an odd
slot, replace a part `p` of color `c ≥ 3` by an uncolored part `c - 2` and an even
part `p - c + 2` of color 2. These parts have sizes at least 1 and 2, respectively.
Color 1 simply becomes uncolored, and in an even slot the restricted color is preserved.
The inverse merges exactly the odd/even pairs whose second part has color 2.

Here we count by recurrences instead. A first part of size `i + 2` has `i + 1` allowed
colors, the same factor as a colored first part of size `i + 1` on a total smaller by
one. The first part of size 1 accounts for the separate term in the restricted recurrence.
The empty composition has weight 1, and the only composition of 1 also has weight 1.
-/

namespace MetaMathlibExt
namespace ColorTwoRestrictedCompositions

/-- A nonempty composition is a first part of size `i + 1` and a composition of `n - i`. -/
private def firstPartEquiv (n : ℕ) :
    (Σ i : Fin (n + 1), Composition (n - (i : ℕ))) ≃ Composition (n + 1) where
  toFun := fun ⟨i, c⟩ =>
    ⟨(i.val + 1) :: c.blocks, by
      simpa using fun p (hp : p ∈ c.blocks) => c.blocks_pos hp, by
      have hi := i.isLt
      simp only [List.sum_cons, c.blocks_sum]
      omega⟩
  invFun
    | ⟨[], _, hs⟩ => by simp at hs
    | ⟨0 :: _, hp, _⟩ => by simpa using hp List.mem_cons_self
    | ⟨(i + 1) :: ps, hp, hs⟩ =>
      ⟨⟨i, by simp only [List.sum_cons] at hs; omega⟩,
        ⟨ps, fun h => hp (List.mem_cons_of_mem _ h), by
          change ps.sum = n - i
          simp only [List.sum_cons] at hs
          omega⟩⟩
  left_inv := by rintro ⟨⟨i, hi⟩, ⟨ps, hp, hs⟩⟩; rfl
  right_inv := by
    rintro ⟨_ | ⟨_ | i, ps⟩, hp, hs⟩
    · simp at hs
    · simpa using hp List.mem_cons_self
    · rfl

private theorem sum_firstPart (n : ℕ) (f g : List ℕ → ℕ) (w : ℕ → ℕ)
    (h : ∀ p ps, f (p :: ps) = w p * g ps) :
    ∑ c : Composition (n + 1), f c.blocks =
      ∑ i : Fin (n + 1), w (i.val + 1) * ∑ c : Composition (n - i.val), g c.blocks := by
  rw [← Equiv.sum_comp (firstPartEquiv n), Fintype.sum_sigma]
  simp only [firstPartEquiv, Equiv.coe_fn_mk, h, Finset.mul_sum]

/-- The number of colors available to a part when color 2 is excluded. -/
private def restrictedColors (p : ℕ) : ℕ := if 2 ≤ p then p - 1 else p

/-- The product of the numbers of allowed colors, summed over the compositions of `k`. -/
private def restrictedCount (k : ℕ) : ℕ :=
  ∑ c : Composition k, (c.blocks.map restrictedColors).prod

private theorem restrictedCount_succ_succ (n : ℕ) :
    restrictedCount (n + 2) = restrictedCount (n + 1) +
      ∑ i : Fin (n + 1), (i.val + 1) * restrictedCount (n - i.val) := by
  calc
    restrictedCount (n + 2) =
        ∑ i : Fin (n + 2), restrictedColors (i.val + 1) * restrictedCount (n + 1 - i.val) :=
      sum_firstPart (n + 1) (fun ps => (ps.map restrictedColors).prod)
        (fun ps => (ps.map restrictedColors).prod) restrictedColors (fun _ _ => rfl)
    _ = _ := by
      rw [Fin.sum_univ_succ]
      simp [restrictedColors]

private theorem oddCount_succ (n : ℕ) :
    positionalColoredCompositionCount 2 1 (n + 1) =
      ∑ i : Fin (n + 1), (i.val + 1) * positionalColoredCompositionCount 2 0 (n - i.val) := by
  refine sum_firstPart n
    (fun ps => (ps.mapIdx fun i p => if (i + 1) % 2 = 1 % 2 then p else 1).prod)
    (fun ps => (ps.mapIdx fun i p => if (i + 1) % 2 = 0 % 2 then p else 1).prod) id ?_
  intro p ps
  have shift (j : ℕ) : (j + 1 + 1) % 2 = 1 % 2 ↔ (j + 1) % 2 = 0 % 2 := by omega
  simp [List.mapIdx_cons, shift]

end ColorTwoRestrictedCompositions

open ColorTwoRestrictedCompositions in
/-- **Avoiding color 2 counts even colored compositions.** For every $k \ge 0$, the number of
$n$-color compositions of $k$ that do not use the color $2$ equals the number
$e(k) = c_{2,0}(k)$ of even colored compositions of $k$, in which only the parts at even
positions are colored. In such an $n$-color composition a part $p \ge 2$ has the $p - 1$ colors
other than $2$ and a part $1$ has its single color, so their number is the sum, over all
compositions $(p_1, \dots, p_r)$ of $k$, of $\prod_i q(p_i)$, where $q(1) = 1$ and
$q(p) = p - 1$ for $p \ge 2$.

The paper states this for positive $k$; at $k = 0$ both sides equal $1$.

Source: Andrew Li and Hua Wang, *Combinatorics of Positional Colored Compositions*, INTEGERS 26
(2026), Article A49, Theorem 1 (`integers-2026-A49-thm-1`). -/
public theorem colorTwoRestrictedCompositions_eq_even (k : ℕ) :
    ∑ c : Composition k, (c.blocks.map fun p => if 2 ≤ p then p - 1 else p).prod =
      positionalColoredCompositionCount 2 0 k := by
  change restrictedCount k = _
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | n
    · have h : (Finset.univ : Finset (Composition 0)) = {Composition.ones 0} := by decide
      simp [restrictedCount, positionalColoredCompositionCount_zero, h, Composition.ones]
    · have h : (Finset.univ : Finset (Composition 1)) = {Composition.ones 1} := by
        symm
        apply Finset.eq_univ_of_card
        simp [composition_card]
      simp [restrictedCount, restrictedColors, positionalColoredCompositionCount, h,
        Composition.ones]
    · have he : positionalColoredCompositionCount 2 0 (n + 2) =
          positionalColoredCompositionCount 2 0 (n + 1) +
            positionalColoredCompositionCount 2 1 (n + 1) :=
        positionalColoredCompositionCount_succ 2 1 (n + 1) (by decide) (by decide) (by omega)
      rw [restrictedCount_succ_succ, he, oddCount_succ, ih (n + 1) (by omega)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [ih (n - i.val) (by omega)]

end MetaMathlibExt
