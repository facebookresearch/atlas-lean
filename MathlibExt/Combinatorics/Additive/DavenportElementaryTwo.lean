/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fin.Embedding
import MathlibExt.Combinatorics.Additive.ConsecutiveOrthogonal
import MathlibExt.NumberTheory.WeightOrthogonal

/-!
# Zero sums in an elementary abelian 2-group

The nonzero coefficients of a dependence over `ZMod 2` select a nonempty zero-sum
subsequence. In the other direction, a nonempty subset of the coordinate vectors has a
nonzero coordinate in its sum.

For a sequence of length $m+a$ in $\mathbb{Z}_2^a$, with $m$ even and $2^a \le m$, the support
of a weight-$m$ vector orthogonal to the coordinate rows gives a zero-sum subsequence of length
$m$. Unlike the source, the statement also includes rank $a=0$, where the group is trivial.

## References

- Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants of `ℤ_n`*,
  INTEGERS 24 (2024), Article A38, pp. 1–16, Theorems 4.1 and 5.2 (pp. 7–8 for 5.2),
  and Lemmas 5.3–5.4 (p. 8). https://math.colgate.edu/~integers/y38/y38.pdf
- Simon Griffiths, *The Erdős–Ginzburg–Ziv theorem with units*, Discrete Mathematics 308 (2008),
  pp. 5473–5484, Lemma 2.5. The even-intersection result is used through
  `MetaMathlibExt.exists_weight_orthogonal` in `MathlibExt.NumberTheory.WeightOrthogonal`.
- John E. Olson, *A combinatorial problem on finite Abelian groups, I*, Journal of Number Theory
  1(1) (1969), pp. 8–10. Theorem 4.1 above is a special case of Olson's result for abelian
  p-groups.
-/

namespace MetaMathlibExt

set_option quotPrecheck false in
/-- The set of positive `k` such that every length-`k` sequence in `M` has an `A`-weighted
zero-sum subsequence; `D_A(M)` is its least element. -/
local notation "davenportSet" R:max M:max A:max => {k : ℕ | 0 < k ∧ ∀ x : Fin k → M,
  ∃ I : Finset (Fin k), I.Nonempty ∧
    ∃ a : Fin k → R, (∀ i ∈ I, a i ∈ A) ∧ ∑ i ∈ I, a i • x i = 0}

private theorem zmod_two_eq_zero_or_one : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide

private theorem sum_support_eq_zero {a k : ℕ} (w : Fin k → ZMod 2) (x : Fin k → Fin a → ZMod 2)
    (horth : ∀ j, ∑ i, w i * x i j = 0) :
    ∑ i ∈ Finset.univ.filter (fun i => w i = 1), x i = 0 := by
  funext j
  simp only [Finset.sum_apply, Pi.zero_apply, Finset.sum_filter]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (horth j)
  rcases zmod_two_eq_zero_or_one (w i) with h | h <;> simp [h]

/-- **Davenport constant of $\mathbb{Z}_2^a$.** Let $\mathbb{Z}_2 = \mathbb{Z}/2\mathbb{Z}$. For
every natural number $a$, the least positive integer $k$ such that every sequence of $k$ elements
of the group $\mathbb{Z}_2^a$ has a nonempty subsequence with sum zero is $a + 1$; that is, the
Davenport constant of $\mathbb{Z}_2^a$ is $a + 1$.

The paper states this for positive $a$; for $a = 0$ both sides equal $1$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Theorem 4.1 (`integers-2024-A38-thm-4-1`). -/
public theorem davenport_zmod_two_pow (a : ℕ) :
    IsLeast (davenportSet (ZMod 2) (Fin a → ZMod 2) ({1} : Set (ZMod 2))) (a + 1) := by
  refine ⟨⟨Nat.succ_pos a, fun x => ?_⟩, ?_⟩
  · -- Apply the independently proved orthogonality lemma to the coordinate rows of `x`.
    obtain ⟨w, hw, horth⟩ := exists_ne_zero_orthogonal le_rfl (fun j i => x i j)
    refine ⟨Finset.univ.filter (fun i => w i = 1), ?_, fun _ => 1, fun _ _ => rfl, ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        (zmod_two_eq_zero_or_one (w i)).resolve_left hi⟩⟩
    · simpa only [one_smul] using sum_support_eq_zero w x horth
  · intro k hk
    by_contra! hlt
    -- The first `k` coordinate vectors cannot have a nonempty zero-sum subsequence.
    let e : Fin k ↪ Fin a := Fin.castLEEmb (Nat.le_of_lt_succ hlt)
    let x (i : Fin k) (j : Fin a) : ZMod 2 := if j = e i then 1 else 0
    obtain ⟨I, ⟨i, hi⟩, w, hw, hsum⟩ := hk.2 x
    have hcoord := congrFun hsum (e i)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hcoord
    rw [Finset.sum_eq_single_of_mem i hi] at hcoord
    · have hwi : w i = 1 := hw i hi
      simp [x, hwi] at hcoord
    · intro j _ hji
      simp [x, Ne.symm (e.injective.ne hji)]

/-- **Zero-sum subsequences of length $m$ in $\mathbb{Z}_2^a$.** Let $a$ and $m$ be natural numbers
with $m$ even and $2^a \le m$, and write $\mathbb{Z}_2 = \mathbb{Z}/2\mathbb{Z}$. Every sequence
$(x_1, \dots, x_{m+a})$ of length $m + a$ in $\mathbb{Z}_2^a$ has a zero-sum subsequence of length
$m$: there is a set $I$ of exactly $m$ indices with $\sum_{i \in I} x_i = 0$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Theorem 5.2 (`integers-2024-A38-thm-5-2`). -/
public theorem exists_zeroSum_card_zmod_two_pow {a m : ℕ} (hme : Even m) (hm : 2 ^ a ≤ m)
    (x : Fin (m + a) → Fin a → ZMod 2) :
    ∃ I : Finset (Fin (m + a)), I.card = m ∧ ∑ i ∈ I, x i = 0 := by
  obtain ⟨w, hcard, horth⟩ := exists_weight_orthogonal hme hm (fun j i => x i j)
  exact ⟨Finset.univ.filter (fun i => w i = 1), hcard, sum_support_eq_zero w x horth⟩

end MetaMathlibExt
