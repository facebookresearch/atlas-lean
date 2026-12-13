/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic

/-!
# Selected carries in the two coefficients of a polynomial Hopf lattice
-/

public section
open Finset
namespace PolynomialLattice
variable {p : ℕ} (hp : p.Prime)

-- Bit j labels the positive level j+1, that is, the wall at p^(j+1).
@[expose]
def mass (p : ℕ) (s : ℕ → Bool) (n : ℕ) :=
  ∑ k ∈ Ico 1 (n + 1), if s (k - 1) then n / p ^ k else 0
@[expose]
def carries (p : ℕ) (i j : ℕ) :=
  (Ico 1 (i + j + 1)).filter fun k => p ^ k ≤ i % p ^ k + j % p ^ k
@[expose]
def chosen (p : ℕ) (s : ℕ → Bool) (i j : ℕ) :=
  (carries p i j).filter fun k => s (k - 1)

include hp

private lemma padded (s : ℕ → Bool) {n b : ℕ} (h : n ≤ b) :
    mass p s n = ∑ k ∈ Ico 1 (b + 1), if s (k - 1) then n / p ^ k else 0 := by
  apply sum_subset (fun k hk => mem_Ico.mpr ⟨(mem_Ico.mp hk).1, by
    have := (mem_Ico.mp hk).2; omega⟩)
  intro k hk hnot
  have hnk : n < k := by have := (mem_Ico.mp hk).1; simp [mem_Ico, this] at hnot; omega
  have hn : n < p ^ k := Nat.lt_pow_of_log_lt hp.one_lt ((Nat.log_le_self p n).trans_lt hnk)
  simp [Nat.div_eq_of_lt hn]

lemma count_carries (i j : ℕ) : (carries p i j).card = ((i + j).choose i).factorization p := by
  rw [Nat.add_comm i j, Nat.factorization_choose' hp (b := j + i + 1) (by
    have := Nat.log_le_self p (j + i); omega)]
  simp only [carries, Nat.add_comm j i]

/-- **In a selected Legendre sum, the addition defect counts just the selected carries.**
At prime $p$, choose any subset of positive levels. For $w(n)$ the sum of
$\lfloor n/p^k\rfloor$ over the chosen levels, $w(i+j)-w(i)-w(j)$ is the number of carries
across those levels in base-$p$ addition of $i$ and $j$.

Source: Derived here for the classification posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 16, printed p. 292. -/
lemma mass_add (s : ℕ → Bool) (i j : ℕ) : mass p s (i + j) =
    mass p s i + mass p s j + (chosen p s i j).card := by
  rw [padded hp s (show i ≤ i + j by omega), padded hp s (show j ≤ i + j by omega)]
  unfold mass chosen carries
  rw [filter_filter, ← Nat.cast_id (Finset.card _), ← sum_boole (R := ℕ), ← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl; intro k hk
  rw [Nat.add_div (pow_pos hp.pos k)]
  by_cases hs : s (k - 1) = true <;> by_cases h : p ^ k ≤ i % p ^ k + j % p ^ k <;> simp [hs, h]

lemma mass_compl (s : ℕ → Bool) (n : ℕ) : mass p s n + mass p (fun k => !(s k)) n =
    n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (b := n + 1) (by have := Nat.log_le_self p n; omega)]
  unfold mass; rw [← sum_add_distrib]; apply sum_congr rfl; intro k _
  cases h : s (k - 1) <;> simp [h]

end PolynomialLattice
