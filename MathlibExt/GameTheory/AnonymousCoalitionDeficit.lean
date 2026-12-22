/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic

/-! # Equal division minimizes the largest anonymous coalition deficit -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AnonymousCoalitionDeficit

open Finset

/-- **Feasible common tolerance for anonymous coalition worth.** There are $n\ge0$ players, and
any coalition with $k$ members has worth $v(k)$. The tolerance $ε$ is feasible when there exists
a real transfer vector that allocates exactly the worth $v(n)$ of the full population and leaves
each coalition no more than $ε$ below its worth. All subsets, including the empty and full ones,
are tested; there is no separate lower bound on individual transfers. For $n=0$ the empty
allocation sums to zero and the empty coalition is the full one, so feasibility means
$v(0)=0$ and $0\le ε$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.2, p. 205, defines the core using efficiency
and coalition stability. The uniform tolerance for a size-dependent game is defined here. -/
def Feasible (n : ℕ) (v : ℕ → ℝ) (ε : ℝ) := ∃ x : Fin n → ℝ, (∑ i, x i) = v n ∧
  ∀ S : Finset (Fin n), v S.card - ε ≤ ∑ i ∈ S, x i

/-- **Equal division works at every feasible tolerance.** For positive population $n$,
arbitrary real worth by size and real tolerance $ε$, an efficient vector meets all coalition
constraints exactly when the equal payment $v(n)/n$ does so. Equivalently each size present
must satisfy $v(k)-k v(n)/n≤ε$. Translating a fixed coalition through all cyclic shifts
counts every player's payment once per coalition member; no symmetry of the original vector
is assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.1, pp. 205–206, discusses the
particular worth given by pairs of miners. The general symmetrization equivalence is proved here. -/
theorem equal_division (n : ℕ) [NeZero n] (v : ℕ → ℝ) (ε : ℝ) :
    Feasible n v ε ↔ ∀ S : Finset (Fin n), v S.card - (S.card : ℝ) * (v n / n) ≤ ε := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  constructor
  · rintro ⟨x, eff, coal⟩ S
    have each (j : Fin n) : v S.card - ε ≤ ∑ i ∈ S, x (i + j) := by
      have h := coal (S.map (Equiv.addRight j).toEmbedding)
      simpa [Finset.sum_map] using h
    have le := sum_le_sum (s := univ) (fun j _ => each j)
    rw [sum_comm] at le
    have sumx (i : Fin n) : (∑ j, x (i + j)) = v n :=
      (Equiv.sum_comp (Equiv.addLeft i) x).trans eff
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sumx] at le
    apply (le_of_sub_nonpos ?_); field_simp [hn.ne']; nlinarith
  · intro allS; refine ⟨fun _ => v n / n, ?_, ?_⟩
    · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    · intro S; simp only [sum_const, nsmul_eq_mul]; linarith [allS S]

/-- **Exact tolerance for an odd number of paired miners.** Suppose there are $2m+1$ miners,
any two can carry one unit, and a coalition of size $k$ can carry $\lfloor k/2\rfloor$ units.
The least uniform additive stability tolerance for efficient real payments is $m/(2m+1)$.
Equal division attains it; the coalitions omitting just one player already force this bound.
It is positive for $m>0$ and is zero for the isolated miner.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.1, pp. 205–206, gives the paired worth,
an even equal split and a three-miner obstruction. The odd-size tolerance is proved here. -/
theorem odd_miners (m : ℕ) :
    let n := 2 * m + 1; let v := fun k : ℕ => ((k / 2 : ℕ) : ℝ)
    IsLeast {ε : ℝ | Feasible n v ε} ((m : ℝ) / n) := by
  intro n v
  have N : 0 < n := by dsimp [n]; omega
  let _ : NeZero n := ⟨N.ne'⟩
  have den : 0 < (n : ℝ) := by exact_mod_cast N
  have V : v n=m := by dsimp [v, n]; exact_mod_cast (by omega : (2 * m + 1) / 2=m)
  have nreal : (n : ℝ) = 2 * m + 1 := by dsimp [n]; push_cast; ring
  constructor
  · apply (equal_division n v _).2; intro S; rw [V]
    let k := S.card
    have cap : k ≤ n := by simpa [k] using card_le_card (subset_univ S)
    have le : (k / 2 : ℕ) ≤ m := by dsimp [n] at cap; omega
    have twice : 2 * ((k / 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : 2 * (k / 2) ≤ k)
    have lm : ((k / 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast le
    change ((k / 2 : ℕ) : ℝ) - (k : ℝ) * (m / n) ≤ m / n; field_simp [den.ne']; rw [nreal]
    nlinarith [mul_le_mul_of_nonneg_right twice (Nat.cast_nonneg m : 0 ≤ (m : ℝ))]
  · intro ε h; let i : Fin n := ⟨0, N⟩; let S := (univ : Finset (Fin n)).erase i
    have size : S.card=2 * m := by
      have k := card_erase_add_one (mem_univ i); rw [card_univ, Fintype.card_fin] at k
      dsimp [S, n] at *; omega
    have hS := (equal_division n v ε).1 h S
    rw [size, V] at hS
    have vm : v (2 * m)=m := by dsimp [v]; exact_mod_cast (by omega : 2 * m / 2=m)
    rw [vm] at hS; field_simp [den.ne'] at hS ⊢; push_cast at hS; rw [nreal] at *; nlinarith

end MathlibExt.GameTheory.AnonymousCoalitionDeficit
