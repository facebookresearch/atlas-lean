/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.NondecreasingDyckSubwords
import Mathlib.Tactic.LinearCombination

/-!
# The up-run-and-down recurrence for non-decreasing Dyck paths

Every occurrence of an up-run in a Dyck word is followed by another step. Partitioning
by that step expresses the new count as the difference of two consecutive up-run counts.

## References

* Rigoberto Flórez, Leandro Junes, Luisa M. Montoya, and José L. Ramírez, *Counting Subwords
  in Non-Decreasing Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6,
  Theorem 13 and Theorem 15 (p. 16 for the latter). We subtract the up-run recurrences of
  Theorem 13 rather than deriving a new generating function for Theorem 15.
-/

namespace MetaMathlibExt

open DyckStep

private def prefixIndicator (w l : List DyckStep) : ℕ := if w.isPrefixOf l then 1 else 0

private theorem prefix_split (m : ℕ) (l : List DyckStep) :
    prefixIndicator (List.replicate m U) (l ++ [D]) =
      prefixIndicator (List.replicate (m + 1) U) (l ++ [D]) +
        prefixIndicator (List.replicate m U ++ [D]) (l ++ [D]) := by
  induction m generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons s l => cases s <;> rfl
  | succ m ih =>
    cases l with
    | nil =>
      simp [prefixIndicator, List.replicate_succ, List.isPrefixOf_cons_cons]
    | cons s l =>
      cases s with
      | U =>
        simpa only [prefixIndicator, List.cons_append, List.replicate_succ,
          List.isPrefixOf_cons_cons, show (U == U) = true from rfl, Bool.true_and] using ih l
      | D =>
        simp [prefixIndicator, List.replicate_succ, List.isPrefixOf_cons_cons]

private theorem count_split_append_down (m : ℕ) (l : List DyckStep) :
    dyckSubwordCount (List.replicate (m + 1) U) (l ++ [D]) =
      dyckSubwordCount (List.replicate (m + 1 + 1) U) (l ++ [D]) +
        dyckSubwordCount (List.replicate (m + 1) U ++ [D]) (l ++ [D]) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have h := prefix_split (m + 1) (s :: l)
    simp only [prefixIndicator, List.cons_append] at h
    simp only [dyckSubwordCount] at ih
    simp only [List.cons_append, dyckSubwordCount, List.tails_cons, List.countP_cons]
    omega

private theorem count_split (m : ℕ) (hm : 1 ≤ m) (p : DyckWord) :
    dyckSubwordCount (List.replicate m U) p.toList =
      dyckSubwordCount (List.replicate (m + 1) U) p.toList +
        dyckSubwordCount (List.replicate m U ++ [D]) p.toList := by
  obtain _ | r := m
  · omega
  by_cases hp : p.toList = []
  · rw [hp]
    rfl
  · rw [← List.dropLast_append_getLast hp, p.getLast_eq_D hp]
    exact count_split_append_down r p.toList.dropLast

private abbrev upTotal (m n : ℕ) : ℕ := nondecreasingDyckSubwordTotal (List.replicate m U) n

private abbrev downTotal (m n : ℕ) : ℕ :=
  nondecreasingDyckSubwordTotal (List.replicate m U ++ [D]) n

private theorem total_split (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    upTotal m n = upTotal (m + 1) n + downTotal m n := by
  simp only [upTotal, downTotal, nondecreasingDyckSubwordTotal, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => count_split m hm p.val

private theorem down_eq_sub (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    (downTotal m n : ℤ) = (upTotal m n : ℤ) - (upTotal (m + 1) n : ℤ) := by
  have h : (upTotal m n : ℤ) = (upTotal (m + 1) n : ℤ) + (downTotal m n : ℤ) := by
    exact_mod_cast total_split m hm n
  omega

private abbrev fibZ (n : ℕ) : ℤ := Nat.fib n
private abbrev evenFib (n : ℕ) : ℤ := fibZ (2 * n)

private theorem fibZ_add_two (n : ℕ) : fibZ (n + 2) = fibZ n + fibZ (n + 1) := by
  simp only [fibZ, Nat.fib_add_two, Nat.cast_add]

private theorem evenFib_step (n : ℕ) :
    evenFib (n + 2) = 3 * evenFib (n + 1) - evenFib n := by
  have h₀ := fibZ_add_two (2 * n)
  have h₁ := fibZ_add_two (2 * n + 1)
  have h₂ := fibZ_add_two (2 * n + 2)
  change fibZ (2 * n + 4) = 3 * fibZ (2 * n + 2) - fibZ (2 * n)
  linear_combination h₂ + h₁ - h₀

-- Telescope the finite weighted Fibonacci sum in the published up-run recurrence.
private theorem weighted_fib (k r : ℕ) (h : r ≤ k) :
    evenFib k - ∑ j ∈ Finset.Icc 1 (r - 1), (j : ℤ) * evenFib (k - j) =
      (r : ℤ) * evenFib (k + 1 - r) + (1 - (r : ℤ)) * evenFib (k - r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    cases r with
    | zero => simp
    | succ r =>
      have hI : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hmem : r + 1 ∉ Finset.Icc 1 r := by simp
      have hrec := evenFib_step (k - (r + 2))
      rw [show k - (r + 2) + 2 = k - r by omega,
        show k - (r + 2) + 1 = k - (r + 1) by omega] at hrec
      have hprev := ih (by omega)
      simp only [Nat.add_sub_cancel, hI, Finset.sum_insert hmem, Nat.cast_succ] at hprev ⊢
      rw [show k + 1 - (r + 1) = k - r by omega] at hprev
      rw [show k + 1 - (r + 1 + 1) = k - (r + 1) by omega]
      linear_combination hprev + ((r : ℤ) + 1) * hrec

private theorem up_recurrence (m n : ℕ) (hm : 1 ≤ m) (hn : m < n) :
    (upTotal m n : ℤ) = 3 * (upTotal m (n - 1) : ℤ) - (upTotal m (n - 2) : ℤ) +
      (m : ℤ) * evenFib (n - m) + (2 - (m : ℤ)) * evenFib (n - m - 1) := by
  have h := (nondecreasingDyck_subword_U_pow m hm).1 n hn
  have s := weighted_fib (n - 2) (m - 1) (by omega)
  rw [show n - 2 + 1 - (m - 1) = n - m by omega,
    show n - 2 - (m - 1) = n - m - 1 by omega,
    show m - 1 - 1 = m - 2 by omega, Nat.cast_sub hm] at s
  have hsum :
      (∑ k ∈ Finset.Icc 1 (m - 2), (k : ℤ) * evenFib (n - k - 2)) =
        ∑ k ∈ Finset.Icc 1 (m - 2), (k : ℤ) * evenFib (n - 2 - k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show n - k - 2 = n - 2 - k by omega]
  change (upTotal m n : ℤ) =
    3 * (upTotal m (n - 1) : ℤ) - (upTotal m (n - 2) : ℤ) + evenFib (n - m) +
      evenFib (n - 2) - ∑ k ∈ Finset.Icc 1 (m - 2), (k : ℤ) * evenFib (n - k - 2) at h
  rw [hsum] at h
  linear_combination h + s

private theorem down_recurrence (m n : ℕ) (hm : 1 ≤ m) (hn : m + 2 ≤ n) :
    (downTotal m n : ℤ) = 3 * (downTotal m (n - 1) : ℤ) - (downTotal m (n - 2) : ℤ) +
      fibZ (2 * (n - m) - 3) + (m : ℤ) * evenFib (n - m - 1) := by
  rw [down_eq_sub m hm n, down_eq_sub m hm (n - 1), down_eq_sub m hm (n - 2)]
  obtain ⟨k, rfl⟩ : ∃ k, n = m + 2 + k := ⟨n - (m + 2), by omega⟩
  have h₁ := up_recurrence m (m + 2 + k) hm (by omega)
  have h₂ := up_recurrence (m + 1) (m + 2 + k) (by omega) (by omega)
  rw [show m + 2 + k - m = k + 2 by omega, show k + 2 - 1 = k + 1 by omega] at h₁ ⊢
  rw [show m + 2 + k - (m + 1) = k + 1 by omega, show k + 1 - 1 = k by omega,
    Nat.cast_add, Nat.cast_one] at h₂
  have hf := evenFib_step k
  have hu := fibZ_add_two (2 * k)
  rw [show 2 * (k + 2) - 3 = 2 * k + 1 by omega]
  change evenFib (k + 1) = evenFib k + fibZ (2 * k + 1) at hu
  linear_combination h₁ - h₂ + (m : ℤ) * hf + hu

/-- **Recurrence for the subword $U^mD$ in non-decreasing Dyck paths.** Let $m \ge 1$. Let
$d_w(n)$ be the total number of occurrences of the subword $w$ over all non-decreasing Dyck paths
of semilength $n$, and let $F_k$ be the Fibonacci numbers ($F_0 = 0$, $F_1 = 1$). Then for every
$n \ge m + 2$,
$$d_{U^mD}(n) = 3\,d_{U^mD}(n-1) - d_{U^mD}(n-2) + F_{2(n-m)-3} + m\,F_{2(n-m-1)};$$
moreover $d_{U^mD}(n) = 0$ for every $n < m$, $d_{U^mD}(m) = 1$, and $d_{U^mD}(m+1) = m + 2$.

The source states the recurrence for $n \ge m$, where $n = m$ and $n = m + 1$ give negative
Fibonacci indices; those two values are the separately stated initial values, and the recurrence
is stated for $n \ge m + 2$.

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Theorem 15
(`jis-2025-25.1.6-thm-15`). -/
public theorem nondecreasingDyck_subword_U_pow_D (m : ℕ) (hm : 1 ≤ m) :
    (∀ n : ℕ, m + 2 ≤ n →
      (nondecreasingDyckSubwordTotal (List.replicate m U ++ [D]) n : ℤ) =
        3 * (nondecreasingDyckSubwordTotal (List.replicate m U ++ [D]) (n - 1) : ℤ)
          - (nondecreasingDyckSubwordTotal (List.replicate m U ++ [D]) (n - 2) : ℤ)
          + (Nat.fib (2 * (n - m) - 3) : ℤ) + (m : ℤ) * (Nat.fib (2 * (n - m - 1)) : ℤ)) ∧
    (∀ n : ℕ, n < m → nondecreasingDyckSubwordTotal (List.replicate m U ++ [D]) n = 0) ∧
    nondecreasingDyckSubwordTotal (List.replicate m U ++ [D]) m = 1 ∧
    nondecreasingDyckSubwordTotal (List.replicate m U ++ [D]) (m + 1) = m + 2 := by
  have h := nondecreasingDyck_subword_U_pow m hm
  have h' := nondecreasingDyck_subword_U_pow (m + 1) (by omega)
  refine ⟨fun n hn => down_recurrence m n hm hn, ?_, ?_, ?_⟩
  · intro n hn
    have e := total_split m hm n
    have hz : upTotal m n = 0 := h.2.1 n hn
    change downTotal m n = 0
    omega
  · have e := total_split m hm m
    have hdiag : upTotal m m = 1 := h.2.2
    have hbelow : upTotal (m + 1) m = 0 := h'.2.1 m (by omega)
    change downTotal m m = 1
    omega
  · have e := up_recurrence m (m + 1) hm (by omega)
    have hdiag : upTotal m m = 1 := h.2.2
    have hbelow : upTotal m (m + 1 - 2) = 0 := h.2.1 _ (by omega)
    rw [show m + 1 - 1 = m by omega, hdiag, hbelow,
      show m + 1 - m = 1 by omega, show (1 : ℕ) - 1 = 0 from rfl,
      show evenFib 1 = 1 from rfl, show evenFib 0 = 0 from rfl] at e
    have v := down_eq_sub m hm (m + 1)
    have hnext : upTotal (m + 1) (m + 1) = 1 := h'.2.2
    rw [hnext] at v
    have r : (downTotal m (m + 1) : ℤ) = (m : ℤ) + 2 := by omega
    exact_mod_cast r

end MetaMathlibExt
