/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Least prize increases supporting a prescribed market occupancy -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MarketSharingTopups

open Finset

/-- **No profitable single-team relocation.** Market $i$ has prize $v_i$ and $n_i$ teams
split it equally. An incumbent at $i$ earns $v_i/n_i$; entering a different market $j$
would earn $v_j/(n_j+1)$. The comparison with $j=i$ is redundant for nonnegative prizes.
Empty markets have no departing team but remain possible destinations.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §8.3 and Proposition 8.3.1, p. 158, give the
market sharing model and potential result. The occupancy test is defined here. -/
def Stable {I : Type*} (n : I → ℕ) (v : I → ℝ) :=
  ∀ i j, 0 < n i → v j / ((n j : ℝ) + 1) ≤ v i / (n i : ℝ)

/-- **Unique least prizes with upward-only adjustments.** For nonnegative initial prizes
$r_i$, let $t$ be the largest original entry payoff $r_j/(n_j+1)$. Among all prize vectors
that weakly increase each prize and make the target occupancies stable, the least vector
in coordinate order is $v_i=\max(r_i,n_i t)$. In particular no increase at an empty
market is needed. The least vector is also the unique one minimizing total expenditure:
any strict excess in one component strictly increases the sum of the adjustments.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §8.3, p. 158, gives equal splitting at an occupied
market. The upward-only implementation and expenditure result is proved here. -/
theorem least {I : Type*} [Fintype I] [Nonempty I] (n : I → ℕ) (r : I → ℝ) (nn : ∀ i, 0 ≤ r i) :
    let t := univ.sup' univ_nonempty (fun j => r j / ((n j : ℝ) + 1))
    let v := fun i => max (r i) ((n i : ℝ) * t)
    let F := fun u : I → ℝ => r ≤ u ∧ Stable n u
    IsLeast {u | F u} v ∧ ∀ u, F u →
      ((∑ i, (u i - r i)) = (∑ i, (v i - r i)) ↔ u=v) := by
  intro t v F
  obtain ⟨j, _, hit⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty
    (fun j => r j / ((n j : ℝ) + 1))
  change t = _ at hit
  have denom (i) : 0 < (n i : ℝ) + 1 := by positivity
  have tz : 0 ≤ t := hit ▸ div_nonneg (nn j) (denom j).le
  have floor (i) : r i / ((n i : ℝ) + 1) ≤ t  :=
    le_sup' (fun j => r j / ((n j : ℝ) + 1)) (mem_univ i)
  have lower (u) (ok : F u) : v ≤ u := by
    intro i; apply max_le (ok.1 i); by_cases h : 0 < n i
    · have le := (div_le_div_iff_of_pos_right (denom j)).2 (ok.1 j)
      rw [← hit] at le; have z := le.trans (ok.2 i j h)
      have p : 0 < (n i : ℝ) := by exact_mod_cast h
      rw [le_div_iff₀ p] at z; linarith
    · have z : n i=0 := by omega
      simpa [z] using (nn i).trans (ok.1 i)
  have valid : F v := by
    refine ⟨(fun i => le_max_left ..), ?_⟩; intro i k pos
    have a : v k / ((n k : ℝ) + 1) ≤ t := by
      apply (div_le_iff₀ (denom _)).2; apply max_le ((div_le_iff₀ (denom _)).1 (floor _)); nlinarith
    apply a.trans; apply (le_div_iff₀ (by exact_mod_cast pos : 0 < (n i : ℝ))).2
    rw [mul_comm]; exact le_max_right ..
  refine ⟨⟨valid, fun _ ok => lower _ ok⟩, ?_⟩
  intro u ok; constructor
  · intro eq; have zero : (∑ i, (u i - v i)) = 0 := by
      rw [sum_sub_distrib]; simp only [sum_sub_distrib] at eq; linarith
    have each := (sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (lower u ok i))).1 zero
    funext i; exact sub_eq_zero.mp (each i (mem_univ _))
  · rintro rfl; rfl

/-- **Feasibility under caps and a shared budget.** With an upper bound $c_i$ on each final
prize and at most $B$ aggregate new expenditure, the prescribed occupancies are attainable
if and only if the least final prize in each coordinate is within its cap and the sum of its
increases is at most $B$. This includes tight caps, zero budgets and unused markets.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Proposition 8.3.1, p. 158, concerns equilibrium
in the given market sharing game. The caps and budget criterion is proved here. -/
theorem budget {I : Type*} [Fintype I] [Nonempty I] (n : I → ℕ) (r c : I → ℝ) (B : ℝ)
    (nn : ∀ i, 0 ≤ r i) : let t := univ.sup' univ_nonempty (fun j => r j / ((n j : ℝ) + 1))
    let v := fun i => max (r i) ((n i : ℝ) * t)
    (∃ u, (r ≤ u ∧ Stable n u) ∧ u ≤ c ∧ (∑ i, (u i - r i)) ≤ B) ↔
      v ≤ c ∧ (∑ i, (v i - r i)) ≤ B := by
  intro t v; have L := (least n r nn).1; constructor
  · rintro ⟨u, ok, cap, cost⟩; have min := L.2 ok
    exact ⟨min.trans cap, (sum_le_sum (fun i _ => sub_le_sub_right (min i) _)).trans cost⟩
  · rintro ⟨cap, cost⟩; exact ⟨v, L.1, cap, cost⟩

end MathlibExt.GameTheory.MarketSharingTopups
