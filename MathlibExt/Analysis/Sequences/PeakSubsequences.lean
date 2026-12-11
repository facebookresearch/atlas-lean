/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Monotone subsequences from tail maxima

An index is a peak if its value dominates its whole tail. Peaks recurring arbitrarily
late supply a nonincreasing subsequence; beyond the last peak every selected term can
be followed by a strictly larger one. Neither case assumes the terms are distinct.
-/

public section

open Filter Topology Set

namespace Subsequence

variable {α : Type*} [LinearOrder α]

/-- **A nonincreasing subsequence of tail maxima.**
Let $(x_n)_{n\ge0}$ take values in a linearly ordered set. Suppose that arbitrarily far
out there is an index $r$ such that $x_m\le x_r$ whenever $m\ge r$. There is a strictly
increasing index map $i:\mathbb N\to\mathbb N$ for which every $i(n)$ has this property
and the sequence $(x_{i(n)})$ is nonincreasing.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §2.3, Exercise 2.3.10(a), p. 81,
https://www.jirka.org/ra/. The hint splits the real case according to the number of peaks;
the explicit selection in a linearly ordered set is derived here. -/
theorem exists_antitone_subsequence_of_frequent_tail_max {x : ℕ → α}
    (h : ∃ᶠ n in atTop, ∀ m ≥ n, x m ≤ x n) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ (∀ n, ∀ m ≥ i n, x m ≤ x (i n)) ∧ Antitone (x ∘ i) := by
  obtain ⟨i, hi, hp⟩ := extraction_of_frequently_atTop h
  exact ⟨i, hi, hp, fun j k hjk ↦ hp j (i k) (hi.monotone hjk)⟩

/-- **A strictly increasing subsequence starting on a peak-free tail.**
Let $(x_n)_{n\ge0}$ be a sequence in a linearly ordered set. Suppose no term at or
after index $N$ dominates its entire tail. There exists a strictly increasing index map
$i:\mathbb N\to\mathbb N$ with $i(0)=N$ for which $(x_{i(n)})$ is strictly increasing.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §2.3, Exercise 2.3.10(a), p. 81,
https://www.jirka.org/ra/. The hint suggests the case of finitely many peaks. The precise
starting index and the linearly ordered target are derived here. -/
theorem exists_strictMono_subsequence_from_of_no_tail_max {x : ℕ → α} {N : ℕ}
    (h : ∀ n ≥ N, ¬ ∀ m ≥ n, x m ≤ x n) :
    ∃ i : ℕ → ℕ, i 0 = N ∧ StrictMono i ∧ StrictMono (x ∘ i) := by
  classical
  let S := {i : ℕ // N ≤ i}
  have hnext (n : S) : ∃ m : S, n.val < m.val ∧ x n.val < x m.val := by
    have hn := h n.val n.property
    push Not at hn
    obtain ⟨m, hm, hgt⟩ := hn
    exact ⟨⟨m, n.property.trans hm⟩, lt_of_le_of_ne hm (fun he ↦ hgt.ne (congrArg x he)), hgt⟩
  choose step hstep using hnext
  let path : ℕ → S := Nat.rec ⟨N, le_rfl⟩ (fun _ n ↦ step n)
  let i (n : ℕ) : ℕ := (path n).val
  exact ⟨i, rfl, strictMono_nat_of_lt_succ fun k ↦ (hstep (path k)).1,
    strictMono_nat_of_lt_succ fun k ↦ (hstep (path k)).2⟩

/-- **Monotone subsequence theorem.**
For every sequence $(x_n)_{n\ge0}$ in a linearly ordered set, there is a strictly
increasing map $i:\mathbb N\to\mathbb N$ such that $(x_{i(n)})$ is nondecreasing or
nonincreasing.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §2.3, Exercise 2.3.10(a), p. 81,
https://www.jirka.org/ra/. The book considers real sequences; the linearly ordered
version is derived here. -/
theorem exists_monotone_or_antitone_subsequence (x : ℕ → α) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ (Monotone (x ∘ i) ∨ Antitone (x ∘ i)) := by
  by_cases h : ∃ᶠ n in atTop, ∀ m ≥ n, x m ≤ x n
  · obtain ⟨i, hi, _, ha⟩ := exists_antitone_subsequence_of_frequent_tail_max h
    exact ⟨i, hi, .inr ha⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (not_frequently.mp h)
    obtain ⟨i, _, hi, hs⟩ := exists_strictMono_subsequence_from_of_no_tail_max hN
    exact ⟨i, hi, .inl hs.monotone⟩

/-- **A convergent monotone subsequence of a bounded real sequence.**
Let $(x_n)_{n\ge0}$ be a real sequence with bounded range. There are a strictly
increasing map $i:\mathbb N\to\mathbb N$ and a real number $a$ such that $(x_{i(n)})$
is nondecreasing or nonincreasing and converges to $a$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §2.3, Exercise 2.3.10(b), p. 81,
https://www.jirka.org/ra/. The exercise deduces Bolzano–Weierstrass from part (a);
retaining monotonicity for the same convergent subsequence is derived here. -/
theorem exists_monotone_convergent_subsequence_of_bounded {x : ℕ → ℝ}
    (h : Bornology.IsBounded (range x)) : ∃ (i : ℕ → ℕ) (a : ℝ), StrictMono i ∧
      (Monotone (x ∘ i) ∨ Antitone (x ∘ i)) ∧ Tendsto (x ∘ i) atTop (𝓝 a) := by
  obtain ⟨i, hi, hm | ha⟩ := exists_monotone_or_antitone_subsequence x
  · exact ⟨i, _, hi, .inl hm,
      tendsto_atTop_ciSup hm (h.bddAbove.mono (range_comp_subset_range i x))⟩
  · exact ⟨i, _, hi, .inr ha,
      tendsto_atTop_ciInf ha (h.bddBelow.mono (range_comp_subset_range i x))⟩

end Subsequence
