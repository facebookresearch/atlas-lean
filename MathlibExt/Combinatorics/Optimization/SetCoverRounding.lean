/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Deterministic rounding of the set-cover linear program

Let $S_j \subseteq E$, for $j$ in a finite index set $J$, be finite subsets of a ground set $E$,
with weights $w_j \ge 0$. The linear-programming relaxation of minimum-weight set cover asks for
$x \in \mathbb{R}^J$ of least weight $\sum_j w_j x_j$ subject to $x_j \ge 0$ for every $j$ and
$\sum_{j : e \in S_j} x_j \ge 1$ for every $e \in E$; such an $x$ is a *fractional cover*. When
every element lies in at most $f$ of the sets, keeping the indices $j$ with $f x_j \ge 1$ rounds
a fractional cover to a set cover, and rounding a fractional cover of least weight gives a set
cover of weight at most $f$ times the least weight of a set cover.

## Main results

* `exists_mem_of_fractionalCover`: if every element lies in at most $f$ of the sets and
  $\sum_{j : e \in S_j} x_j \ge 1$ for every $e$, then every element lies in a set $S_j$ with
  $f x_j \ge 1$ (Williamson–Shmoys, Lemma 1.5);
* `exists_isMinOn_fractionalCover`: if every element lies in some set and $w \ge 0$, some
  fractional cover has weight at most the weight of every fractional cover;
* `sum_rounding_le_of_isMinOn`: rounding a fractional cover of least weight gives indices of
  weight at most $f$ times the weight of every set cover (Williamson–Shmoys, Theorem 1.6).

## References

* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
  University Press (2011): §1.2, the integer program (1.1) and its relaxation (1.2), p. 18;
  §1.3, Lemma 1.5 and Theorem 1.6, pp. 19–20.
-/

open Finset

namespace MathlibExt.Combinatorics.Optimization.SetCoverRounding

@[expose] public section

variable {E J : Type*} [Fintype J] [DecidableEq E]

/-- **Rounding a fractional cover gives a set cover** (Williamson–Shmoys, Lemma 1.5). Let
$S_j \subseteq E$, for $j$ in a finite index set $J$, be finite sets and let $f$ be a natural
number such that every element $e \in E$ lies in at most $f$ of the sets $S_j$. Let
$x \in \mathbb{R}^J$ satisfy $\sum_{j : e \in S_j} x_j \ge 1$ for every $e \in E$. Then every
element $e \in E$ lies in some set $S_j$ with $f x_j \ge 1$.

Source: D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
University Press (2011), §1.3, Lemma 1.5, p. 19. -/
theorem exists_mem_of_fractionalCover (S : J → Finset E) (f : ℕ)
    (hf : ∀ e, (univ.filter fun j => e ∈ S j).card ≤ f) (x : J → ℝ)
    (hx : ∀ e, 1 ≤ ∑ j with e ∈ S j, x j) (e : E) : ∃ j, e ∈ S j ∧ 1 ≤ (f : ℝ) * x j := by
  by_contra h
  simp only [not_exists, not_and, not_le] at h
  have hne : (univ.filter fun j => e ∈ S j).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := hx e
    rw [hemp, Finset.sum_empty] at this
    linarith
  have hlt : ∑ j with e ∈ S j, (f : ℝ) * x j < ∑ j with e ∈ S j, (1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hne fun j hj => h j (Finset.mem_filter.mp hj).2
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at hlt
  have hcard : ((univ.filter fun j => e ∈ S j).card : ℝ) ≤ f := by exact_mod_cast hf e
  have hmul := mul_le_mul_of_nonneg_left (hx e) (Nat.cast_nonneg (α := ℝ) f)
  linarith

/-- **Weight of a rounded fractional solution** (Williamson–Shmoys, proof of Theorem 1.6). Let $J$
be a finite index set, let $f$ be a natural number and let $w, x \in \mathbb{R}^J$ satisfy
$w_j \ge 0$ and $x_j \ge 0$ for every $j$. Then the total weight of the indices $j$ with
$f x_j \ge 1$ is at most $f \sum_j w_j x_j$.

Source: D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
University Press (2011), §1.3, proof of Theorem 1.6, pp. 19–20. -/
private theorem sum_rounding_le (f : ℕ) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (x : J → ℝ)
    (hx0 : ∀ j, 0 ≤ x j) : ∑ j with 1 ≤ (f : ℝ) * x j, w j ≤ f * ∑ j, w j * x j := by
  calc ∑ j with 1 ≤ (f : ℝ) * x j, w j
      ≤ ∑ j with 1 ≤ (f : ℝ) * x j, w j * ((f : ℝ) * x j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h1 := (Finset.mem_filter.mp hj).2
        nlinarith [hw j]
    _ ≤ ∑ j, w j * ((f : ℝ) * x j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
          mul_nonneg (hw j) (mul_nonneg (Nat.cast_nonneg f) (hx0 j))
    _ = f * ∑ j, w j * x j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

/-- **Existence of an optimal fractional cover** (Williamson–Shmoys, relaxation (1.2)). Let
$S_j \subseteq E$, for $j$ in a finite index set $J$, be finite sets such that every element
$e \in E$ lies in some $S_j$, and let $w \in \mathbb{R}^J$ satisfy $w_j \ge 0$ for every $j$.
Then there is $x \in \mathbb{R}^J$ with $x_j \ge 0$ for every $j$ and
$\sum_{j : e \in S_j} x_j \ge 1$ for every $e$, such that $\sum_j w_j x_j \le \sum_j w_j y_j$
for every $y \in \mathbb{R}^J$ with the same two properties.

Source: D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
University Press (2011), §1.2, the linear program (1.2) and the remark that the constraints
$x_j \le 1$ are redundant, p. 18. -/
theorem exists_isMinOn_fractionalCover (S : J → Finset E) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hS : ∀ e, ∃ j, e ∈ S j) :
    ∃ x : J → ℝ, ((∀ j, 0 ≤ x j) ∧ ∀ e, 1 ≤ ∑ j with e ∈ S j, x j) ∧
      ∀ y : J → ℝ, (∀ j, 0 ≤ y j) → (∀ e, 1 ≤ ∑ j with e ∈ S j, y j) →
        ∑ j, w j * x j ≤ ∑ j, w j * y j := by
  set K : Set (J → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) ∩
    ⋂ e, {x | 1 ≤ ∑ j with e ∈ S j, x j} with hKdef
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_iInter fun e => isClosed_le continuous_const
      (continuous_finsetSum _ fun j _ => continuous_apply j))
  have hone : (fun _ => (1 : ℝ)) ∈ K := by
    refine ⟨fun j _ => ⟨zero_le_one, le_rfl⟩, Set.mem_iInter.mpr fun e => ?_⟩
    obtain ⟨j, hj⟩ := hS e
    exact Finset.single_le_sum (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  obtain ⟨x, hxK, hmin⟩ := hK.exists_isMinOn ⟨_, hone⟩
    (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)).continuousOn
  refine ⟨x, ⟨fun j => (hxK.1 j (Set.mem_univ j)).1, fun e => Set.mem_iInter.mp hxK.2 e⟩,
    fun y hy0 hy => ?_⟩
  have hy'K : (fun j => min (y j) 1) ∈ K := by
    refine ⟨fun j _ => ⟨le_min (hy0 j) zero_le_one, min_le_right _ _⟩,
      Set.mem_iInter.mpr fun e => ?_⟩
    change 1 ≤ ∑ j with e ∈ S j, min (y j) 1
    by_cases h : ∃ j, e ∈ S j ∧ 1 ≤ y j
    · obtain ⟨j, hj, hyj⟩ := h
      calc (1 : ℝ) = min (y j) 1 := (min_eq_right hyj).symm
        _ ≤ _ := Finset.single_le_sum (f := fun j => min (y j) 1)
            (fun i _ => le_min (hy0 i) zero_le_one)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    · simp only [not_exists, not_and, not_le] at h
      calc (1 : ℝ) ≤ ∑ j with e ∈ S j, y j := hy e
        _ = ∑ j with e ∈ S j, min (y j) 1 :=
            Finset.sum_congr rfl fun j hj =>
              (min_eq_left (h j (Finset.mem_filter.mp hj).2).le).symm
  calc ∑ j, w j * x j ≤ ∑ j, w j * min (y j) 1 := isMinOn_iff.mp hmin _ hy'K
    _ ≤ ∑ j, w j * y j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hw j)

/-- **Rounding an optimal fractional cover is an $f$-approximation** (Williamson–Shmoys,
Theorem 1.6). Let $S_j \subseteq E$, for $j$ in a finite index set $J$, be finite sets, let $f$
be a natural number such that every element $e \in E$ lies in at most $f$ of the sets, and let
$w \in \mathbb{R}^J$ satisfy $w_j \ge 0$ for every $j$. Let $x \in \mathbb{R}^J$ satisfy
$x_j \ge 0$ for every $j$ and $\sum_{j : e \in S_j} x_j \ge 1$ for every $e$, and assume that
$\sum_j w_j x_j \le \sum_j w_j y_j$ for every $y \in \mathbb{R}^J$ with these two properties.
Then for every finite set $I \subseteq J$ such that every element lies in some $S_j$ with
$j \in I$, the indices $j$ with $f x_j \ge 1$ have total weight at most $f \sum_{j \in I} w_j$.

Source: D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
University Press (2011), §1.3, Theorem 1.6 and its proof, pp. 19–20, with
$Z_{LP}^* \le \mathrm{OPT}$ from §1.2, p. 18. -/
theorem sum_rounding_le_of_isMinOn (S : J → Finset E) (f : ℕ) (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (x : J → ℝ) (hx0 : ∀ j, 0 ≤ x j)
    (hmin : ∀ y : J → ℝ, (∀ j, 0 ≤ y j) → (∀ e, 1 ≤ ∑ j with e ∈ S j, y j) →
      ∑ j, w j * x j ≤ ∑ j, w j * y j)
    (I : Finset J) (hI : ∀ e, ∃ j ∈ I, e ∈ S j) :
    ∑ j with 1 ≤ (f : ℝ) * x j, w j ≤ f * ∑ j ∈ I, w j := by
  classical
  have hind : ∑ j, w j * x j ≤ ∑ j, w j * (if j ∈ I then 1 else 0) := by
    refine hmin _ (fun j => by split_ifs <;> norm_num) fun e => ?_
    obtain ⟨j, hjI, hj⟩ := hI e
    calc (1 : ℝ) = if j ∈ I then 1 else 0 := by simp [hjI]
      _ ≤ ∑ i with e ∈ S i, (if i ∈ I then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun i => if i ∈ I then (1 : ℝ) else 0)
            (fun i _ => by split_ifs <;> norm_num)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  have hsum : ∑ j, w j * (if j ∈ I then 1 else 0) = ∑ j ∈ I, w j := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  calc ∑ j with 1 ≤ (f : ℝ) * x j, w j ≤ f * ∑ j, w j * x j := sum_rounding_le f w hw x hx0
    _ ≤ f * ∑ j ∈ I, w j := by
        rw [← hsum]
        exact mul_le_mul_of_nonneg_left hind (Nat.cast_nonneg f)

end

end MathlibExt.Combinatorics.Optimization.SetCoverRounding
