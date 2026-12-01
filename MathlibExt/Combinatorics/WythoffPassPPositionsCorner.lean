/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WythoffPassCornerMembership
import Mathlib.Data.Fintype.Basic

/-!
# P-positions in the nine-by-nine corner of Wythoff's game

For natural pile sizes `x, y ≤ 8`, this module identifies the P-positions of classical Wythoff's
game, Wythoff's game with the pass still available, and Wythoff's game plus a pile of one stone.
We certify the Grundy tables by checking that each entry is the least value missing from its
followers. All moves stay in the corner and decrease the sum of the pile sizes or spend the
extra move, so the mex recursion identifies these entries with the Grundy numbers.

## References

* Ryohei Miyadera, Hikaru Manabe, and Masanori Fukui, *Wythoff's Game with a Pass*,
  INTEGERS 25 (2025), Article G4, pp. 1–13, Lemma 1 and Figures 3–5 (p. 7).
  https://math.colgate.edu/~integers/zg4/zg4.pdf
-/

namespace MetaMathlibExt

/-- Rows are indexed by the first pile and columns by the second. Both variants use the same
classical table after the extra move is spent. -/
private def cornerValue (strict p : Bool) (x y : ℕ) : ℕ :=
  let rows : List (List ℕ) :=
    if !p then
      [[0, 1, 2, 3, 4, 5, 6, 7, 8],
       [1, 2, 0, 4, 5, 3, 7, 8, 6],
       [2, 0, 1, 5, 3, 4, 8, 6, 7],
       [3, 4, 5, 6, 2, 0, 1, 9, 10],
       [4, 5, 3, 2, 7, 6, 9, 0, 1],
       [5, 3, 4, 0, 6, 8, 10, 1, 2],
       [6, 7, 8, 1, 9, 10, 3, 4, 5],
       [7, 8, 6, 9, 0, 1, 4, 5, 3],
       [8, 6, 7, 10, 1, 2, 5, 3, 4]]
    else if strict then
      [[0, 2, 1, 4, 3, 6, 5, 8, 7],
       [2, 1, 3, 0, 6, 4, 8, 7, 5],
       [1, 3, 2, 6, 4, 0, 7, 5, 8],
       [4, 0, 6, 3, 1, 2, 9, 10, 11],
       [3, 6, 4, 1, 5, 7, 10, 2, 0],
       [6, 4, 0, 2, 7, 9, 11, 3, 1],
       [5, 8, 7, 9, 10, 11, 4, 0, 6],
       [8, 7, 5, 10, 2, 3, 0, 6, 4],
       [7, 5, 8, 11, 0, 1, 6, 4, 10]]
    else
      [[1, 0, 3, 2, 5, 4, 7, 6, 9],
       [0, 3, 1, 5, 4, 2, 6, 9, 7],
       [3, 1, 0, 4, 2, 5, 9, 7, 6],
       [2, 5, 4, 7, 3, 1, 0, 8, 11],
       [5, 4, 2, 3, 6, 7, 8, 1, 0],
       [4, 2, 5, 1, 7, 9, 11, 0, 3],
       [7, 6, 9, 0, 8, 11, 2, 5, 4],
       [6, 9, 7, 8, 1, 0, 5, 4, 2],
       [9, 7, 6, 11, 0, 3, 4, 2, 5]]
  ((rows[x]?).getD [])[y]?.getD 0

private def missingFromTable (strict p : Bool) (x y m : ℕ) : Prop :=
  (∀ u < x, cornerValue strict p u y ≠ m) ∧
    (∀ v < y, cornerValue strict p x v ≠ m) ∧
    (∀ t < min x y + 1, 1 ≤ t → cornerValue strict p (x - t) (y - t) ≠ m) ∧
    (p = true → (strict = false ∨ 0 < x + y) → cornerValue strict false x y ≠ m)

private instance (strict p : Bool) (x y m : ℕ) : Decidable (missingFromTable strict p x y m) := by
  unfold missingFromTable
  infer_instance

set_option maxHeartbeats 2000000 in
-- The kernel checks all 81 positions for each combination of flags.
private theorem cornerValue_isLeast : ∀ (strict p : Bool) (x y : Fin 9),
    missingFromTable strict p x y (cornerValue strict p x y) ∧
      ∀ m < cornerValue strict p x y, ¬ missingFromTable strict p x y m := by
  decide

private theorem grundy_eq_cornerValue (strict p : Bool) (x y : ℕ) (hx : x < 9) (hy : y < 9) :
    wythoffExtraMoveGrundy strict x y p = cornerValue strict p x y := by
  generalize hn : 2 * (x + y) + p.toNat = n
  induction n using Nat.strong_induction_on generalizing x y p with
  | ind n ih =>
    let missing : Set ℕ := {m | (∀ u < x, wythoffExtraMoveGrundy strict u y p ≠ m) ∧
      (∀ v < y, wythoffExtraMoveGrundy strict x v p ≠ m) ∧
      (∀ t, 1 ≤ t → t ≤ x → t ≤ y →
        wythoffExtraMoveGrundy strict (x - t) (y - t) p ≠ m) ∧
      (p = true → (strict = false ∨ 0 < x + y) → wythoffExtraMoveGrundy strict x y false ≠ m)}
    have hmissing (m : ℕ) : m ∈ missing ↔ missingFromTable strict p x y m := by
      simp only [missing, Set.mem_ofPred_eq, missingFromTable, Nat.lt_succ_iff, le_min_iff, and_imp]
      refine and_congr (forall_congr' fun u => imp_congr_right fun hu => ?_) ?_
      · rw [ih _ (by omega) p u y (by omega) hy rfl]
      refine and_congr (forall_congr' fun v => imp_congr_right fun hv => ?_) ?_
      · rw [ih _ (by omega) p x v hx (by omega) rfl]
      refine and_congr (forall_congr' fun t => ?_) (imp_congr_right fun hp => ?_)
      · constructor
        · intro h htx hty ht
          rw [← ih _ (by omega) p (x - t) (y - t) (by omega) (by omega) rfl]
          exact h ht htx hty
        · intro h ht htx hty
          rw [ih _ (by omega) p (x - t) (y - t) (by omega) (by omega) rfl]
          exact h htx hty ht
      · subst p
        rw [ih _ (by simp at hn ⊢; omega) false x y hx hy rfl]
    obtain ⟨hvalue, hsmaller⟩ := cornerValue_isLeast strict p ⟨x, hx⟩ ⟨y, hy⟩
    rw [wythoffExtraMoveGrundy_eq]
    change sInf missing = cornerValue strict p x y
    have hmem := (hmissing _).mpr hvalue
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ fun m hm => ?_)
    exact le_of_not_gt fun hlt => hsmaller m hlt ((hmissing _).mp hm)

private theorem cornerValue_zero_iff : ∀ x y : Fin 9,
    (cornerValue true false x y = 0 ↔ ((x : ℕ), (y : ℕ)) ∈ wythoffPassSetA) ∧
      (cornerValue true true x y = 0 ↔ ((x : ℕ), (y : ℕ)) ∈ wythoffPassSetB) ∧
      (cornerValue false true x y = 0 ↔ ((x : ℕ), (y : ℕ)) ∈ wythoffPassSetC) := by
  simp only [mem_wythoffPassSetA_iff, mem_wythoffPassSetB_iff, mem_wythoffPassSetC_iff]
  decide

/-- **P-positions of Wythoff's game with a pass for $x, y \le 8$.** Let $\mathcal{G}_1(x, y, p)$ be
the Grundy number of Wythoff's game with a one-time pass ($p = 1$: the pass is still available;
$p = 0$: classical Wythoff's game), and $\mathcal{G}_2(x, y, p)$ the Grundy number of the sum of
Wythoff's game and a pile of $p$ stones. Let
$A = \{(0, 0), (1, 2), (2, 1), (3, 5), (5, 3), (4, 7), (7, 4)\}$,
$B = \{(0, 0), (1, 3), (3, 1), (2, 5), (5, 2), (4, 8), (8, 4), (6, 7), (7, 6)\}$ and
$C = \{(0, 1), (1, 0), (2, 2), (3, 6), (6, 3), (4, 8), (8, 4), (5, 7), (7, 5)\}$. Then for all
natural numbers $x \le 8$ and $y \le 8$: $\mathcal{G}_1(x, y, 0) = 0$ if and only if
$(x, y) \in A$; $\mathcal{G}_1(x, y, 1) = 0$ if and only if $(x, y) \in B$; and
$\mathcal{G}_2(x, y, 1) = 0$ if and only if $(x, y) \in C$.

Source: Ryohei Miyadera, Hikaru Manabe, and Masanori Fukui, *Wythoff's Game with a Pass*,
INTEGERS 25 (2025), Article G4, Lemma 1 (`integers-2025-G4-lem-1`). -/
public theorem wythoffPass_pPositions_le_eight (x y : ℕ) (hx : x ≤ 8) (hy : y ≤ 8) :
    (wythoffPassGrundy x y false = 0 ↔ (x, y) ∈ wythoffPassSetA) ∧
      (wythoffPassGrundy x y true = 0 ↔ (x, y) ∈ wythoffPassSetB) ∧
      (wythoffPlusStoneGrundy x y true = 0 ↔ (x, y) ∈ wythoffPassSetC) := by
  change (wythoffExtraMoveGrundy true x y false = 0 ↔ (x, y) ∈ wythoffPassSetA) ∧
    (wythoffExtraMoveGrundy true x y true = 0 ↔ (x, y) ∈ wythoffPassSetB) ∧
    (wythoffExtraMoveGrundy false x y true = 0 ↔ (x, y) ∈ wythoffPassSetC)
  have hx' := Nat.lt_succ_of_le hx
  have hy' := Nat.lt_succ_of_le hy
  simp only [grundy_eq_cornerValue _ _ _ _ hx' hy']
  exact cornerValue_zero_iff ⟨x, hx'⟩ ⟨y, hy'⟩

end MetaMathlibExt
