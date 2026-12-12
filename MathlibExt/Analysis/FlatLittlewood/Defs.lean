/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Flat Littlewood polynomials: shared definitions

Definitions shared by the modules of the proof of the theorem of Balister, Bollobás, Morris,
Sahasrabudhe and Tiba (*Flat Littlewood polynomials exist*, Ann. of Math. 192 (2020)) that some
Littlewood polynomial of each degree $n \ge 2$ has modulus between $\delta\sqrt n$ and
$\Delta\sqrt n$ on the unit circle.

The proof writes the polynomial, multiplied by $z^{-2n}$, as
$1 + 2c(\theta) + 2i\,(s_e(\theta) + s_o(\theta))$, where $c$ is a cosine polynomial on a set of
even frequencies, $s_e$ a sine polynomial on the other even frequencies and $s_o$ a sine
polynomial on the odd frequencies. The cosine polynomial is small only on a family of short,
well-separated grid intervals (`BadFamily`); the odd sine polynomial is large there.
-/

@[expose] public section

namespace MathlibExt.Analysis.FlatLittlewood

open Real

/-- **Even frequencies.** The even integers $k$ with $1 \le k \le 2n$. -/
def evenRange (n : ℕ) : Finset ℕ := (Finset.Icc 1 (2 * n)).filter Even

/-- **Odd frequencies.** The odd integers $k$ with $k < 2n$, that is $1, 3, \ldots, 2n - 1$. -/
def oddRange (n : ℕ) : Finset ℕ := (Finset.range (2 * n)).filter Odd

/-- **Bad interval family.** A family of $N$ closed intervals $[a_i\pi/n, b_i\pi/n]$ in
$[0, \pi/2]$ with natural-number endpoints $a_i < b_i \le a_i + 6$, listed in increasing order
with gaps $a_j \ge b_i + 1$ for $i < j$, and with $100 \le a_i$ and $2 b_i + 200 \le n$, so that
every interval stays at distance at least $100\pi/n$ from $0$ and from $\pi/2$. -/
structure BadFamily (n : ℕ) where
  /-- The number of intervals. -/
  N : ℕ
  /-- Left endpoints, in units of $\pi/n$. -/
  a : Fin N → ℕ
  /-- Right endpoints, in units of $\pi/n$. -/
  b : Fin N → ℕ
  a_lt_b : ∀ i, a i < b i
  b_le : ∀ i, b i ≤ a i + 6
  sep : ∀ i j : Fin N, i < j → b i + 1 ≤ a j
  hundred_le : ∀ i, 100 ≤ a i
  le_half : ∀ i, 2 * b i + 200 ≤ n

/-- **Membership in a bad family.** $\theta$ lies in $[a_i\pi/n, b_i\pi/n]$ for some $i$. -/
def BadFamily.Mem {n : ℕ} (F : BadFamily n) (θ : ℝ) : Prop :=
  ∃ i, (F.a i : ℝ) * π / n ≤ θ ∧ θ ≤ (F.b i : ℝ) * π / n

/-- **Cosine part (Balister et al., Theorem 2.3 and Lemma 3.2).** For every $G \ge 40$ there are
$n_0$ and $\delta > 0$ such that for every $n \ge n_0$ there are a set $C$ of even frequencies in
$[1, 2n]$, signs $e_k = \pm 1$ on all even $k \in [1, 2n]$ and a bad family of at most
$2^{-G} n$ intervals such that the cosine polynomial $c(\theta) = \sum_{k \in C} e_k \cos k\theta$
satisfies $|c| \le \sqrt n$ everywhere and $|c(\theta)| \ge \delta\sqrt n$ on $[0, \pi/2]$ off
the family, and the even sine polynomial $\sum_{k \notin C} e_k \sin k\theta$ over the other even
frequencies is at most $6\sqrt n$ in absolute value everywhere. -/
def CosinePartStatement : Prop :=
  ∀ G : ℕ, 40 ≤ G → ∃ n₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ n ≥ n₀,
    ∃ (C : Finset ℕ) (e : ℕ → ℤ) (F : BadFamily n),
      C ⊆ evenRange n ∧
      (F.N : ℝ) ≤ (2 : ℝ)⁻¹ ^ G * n ∧
      (∀ k ∈ evenRange n, e k = 1 ∨ e k = -1) ∧
      (∀ θ : ℝ, |∑ k ∈ C, (e k : ℝ) * cos (k * θ)| ≤ √n) ∧
      (∀ θ : ℝ, |∑ k ∈ evenRange n \ C, (e k : ℝ) * sin (k * θ)| ≤ 6 * √n) ∧
      (∀ θ : ℝ, 0 ≤ θ → θ ≤ π / 2 → ¬ F.Mem θ →
        δ * √n ≤ |∑ k ∈ C, (e k : ℝ) * cos (k * θ)|)

/-- **Odd sine part (Balister et al., Theorem 2.4).** There are $\gamma > 0$, $n_0$ and $\Delta$
such that for every $n \ge n_0$ and every bad family of at most $\gamma n$ intervals there are signs
$e_k = \pm 1$ on the odd $k < 2n$ whose sine polynomial $s(\theta) = \sum e_k \sin k\theta$
satisfies $|s| \le \Delta\sqrt n$ everywhere and $|s(\theta)| \ge 7\sqrt n$ for every
$\theta \in [0, \pi/2]$ in the family. -/
def OddSinePartStatement : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∃ n₀ : ℕ, ∃ Δ : ℝ, ∀ n ≥ n₀, ∀ F : BadFamily n, (F.N : ℝ) ≤ γ * n →
    ∃ e : ℕ → ℤ, (∀ k ∈ oddRange n, e k = 1 ∨ e k = -1) ∧
      (∀ θ : ℝ, |∑ k ∈ oddRange n, (e k : ℝ) * sin (k * θ)| ≤ Δ * √n) ∧
      (∀ θ : ℝ, 0 ≤ θ → θ ≤ π / 2 → F.Mem θ →
        7 * √n ≤ |∑ k ∈ oddRange n, (e k : ℝ) * sin (k * θ)|)

/-- **Linear discrepancy with weights (after Spencer; Balister et al., Corollary 4.2).** There are
constants $A, B, D > 0$ such that for every $n$, every finite family of vectors
$v_j \in \mathbb{R}^n$, every $x_0 \in [-1, 1]^n$ and all $c_j \ge 0$ with
$\sum_j \exp(-c_j^2/A) \le n/B$, some $x \in \{-1, 1\}^n$ has
$|\langle x - x_0, v_j\rangle| \le (c_j + D)\sqrt n \max_i |v_{j,i}|$ for every $j$. -/
def DiscrepancyStatement : Prop :=
  ∃ A B D : ℝ, 0 < A ∧ 0 < B ∧ 0 < D ∧
    ∀ (n : ℕ) (ι : Type) [Fintype ι] (v : ι → Fin n → ℝ) (c : ι → ℝ) (x₀ : Fin n → ℝ),
      (∀ j, 0 ≤ c j) → (∀ i, |x₀ i| ≤ 1) → ∑ j, Real.exp (-(c j) ^ 2 / A) ≤ n / B →
      ∃ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) ∧
        ∀ j, |∑ i, (x i - x₀ i) * v j i| ≤ (c j + D) * √n * ‖v j‖

/-- **Divided-difference mean value theorem.** If $f$ is $k$ times continuously differentiable
and $y_0 < \dots < y_k$, then for some $\xi \in [y_0, y_k]$,
$f^{(k)}(\xi) = k! \sum_i f(y_i) / \prod_{j \ne i} (y_i - y_j)$. -/
def DividedDifferenceStatement : Prop :=
  ∀ (k : ℕ) (f : ℝ → ℝ), ContDiff ℝ k f → ∀ y : Fin (k + 1) → ℝ, StrictMono y →
    ∃ ξ ∈ Set.Icc (y 0) (y (Fin.last k)),
      iteratedDeriv k f ξ = (k.factorial : ℝ) *
        ∑ i, f (y i) / ∏ j ∈ Finset.univ.erase i, (y i - y j)

end MathlibExt.Analysis.FlatLittlewood
