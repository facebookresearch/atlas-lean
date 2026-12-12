/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.NoiseOperator
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Dictatorship tests

A dictatorship test for a predicate $P \subseteq A^k$ queries a function $F$ on $A^R$ whose values
are probability distributions on $A$; a function $A^R \to A$ is the case of point masses. The test
picks one of finitely many column distributions $\mu_j$ on $A^k$ according to fixed weights, draws
the $R$ columns of a $k \times R$ matrix independently from $\mu_j$, queries $F$ at the $k$ rows,
draws a label from each of the $k$ values of $F$, and accepts when the $k$ labels form a tuple in
$P$. It has perfect completeness when every dictator $z \mapsto z_i$ passes with probability $1$,
and soundness $s$ when, for some $\tau > 0$ and $\delta \in (0, 1]$ and every $R$, every function
whose noisy influences are small passes with probability at most $s$. Influences and noise are
taken with respect to the marginals of the column distributions.

## References

* A. Bhangale, S. Khot, D. Minzer, "On approximability of satisfiable k-CSPs: I", STOC (2022),
  ECCC TR22-061; journal version: computational complexity 34 (2025), article 8.
-/

@[expose] public section

namespace Cslib.Complexity.CSP

/-- **Dictatorship tests.** A dictatorship test with labels in $A$ and $k$ queries consists of a
number $r$ of column distributions, a probability distribution `weight` on $\{0, \dots, r - 1\}$
and, for each $j < r$, a probability distribution `column j` on $A^k$.

Source: A. Bhangale, S. Khot, D. Minzer, "On approximability of satisfiable k-CSPs: I", STOC
(2022), ECCC TR22-061; journal version: computational complexity 34 (2025), article 8,
Definition 1.3 and Figure 2.2. -/
structure DictatorshipTest (A : Type*) (k : ℕ) where
  /-- The number of column distributions. -/
  size : ℕ
  /-- The probability of using each column distribution. -/
  weight : PMF (Fin size)
  /-- The column distributions, on `k`-tuples of labels. -/
  column : Fin size → PMF (Fin k → A)

namespace DictatorshipTest

variable {A : Type*} [Fintype A] {k : ℕ}

open Classical in
/-- **Acceptance probability of a dictatorship test.** Let $T$ be a dictatorship test with labels
in $A$ and $k$ queries, with weights $w_j$ and column distributions $\mu_j$, let
$P \subseteq A^k$, and let $F$ map each $z \in A^R$ to a probability distribution $F(z)$ on $A$.
The acceptance probability of $F$ is
$\sum_j w_j \sum_t \prod_{i < R} \mu_j(t_i) \sum_{\sigma \in P} \prod_{p < k} F(t^{(p)})(\sigma_p)$,
where $t = (t_0, \dots, t_{R-1})$ ranges over the $R$-tuples of columns $t_i \in A^k$ and
$t^{(p)} = (t_0(p), \dots, t_{R-1}(p)) \in A^R$ is the row of position $p$. It is the probability
that labels drawn independently from $F(t^{(0)}), \dots, F(t^{(k-1)})$ form a tuple in $P$, when
$j$ is drawn with probability $w_j$ and the columns $t_i$ independently from $\mu_j$.

Source: A. Bhangale, S. Khot, D. Minzer, "On approximability of satisfiable k-CSPs: I", STOC
(2022), ECCC TR22-061; journal version: computational complexity 34 (2025), article 8,
Figure 2.2 and equation (2.22). -/
noncomputable def acceptance (T : DictatorshipTest A k) (P : Set (Fin k → A)) {R : ℕ}
    (F : (Fin R → A) → PMF A) : ℝ :=
  ∑ j, (T.weight j).toReal * ∑ t : Fin R → Fin k → A, ((T.column j).iidTuple R t).toReal *
    ∑ σ with σ ∈ P, ∏ p, (F (fun i ↦ t i p) (σ p)).toReal

/-- **Perfect completeness of a dictatorship test.** A dictatorship test $T$ for a predicate
$P \subseteq A^k$ has perfect completeness if for every $R$ and every coordinate $i < R$ the
dictator $z \mapsto z_i$ on $A^R$, whose values are the point masses at $z_i$, has acceptance
probability $1$.

Source: A. Bhangale, S. Khot, D. Minzer, "On approximability of satisfiable k-CSPs: I", STOC
(2022), ECCC TR22-061; journal version: computational complexity 34 (2025), article 8,
Section 2.3.1. -/
def HasPerfectCompleteness (T : DictatorshipTest A k) (P : Set (Fin k → A)) : Prop :=
  ∀ (R : ℕ) (i : Fin R), T.acceptance P (fun z : Fin R → A ↦ PMF.pure (z i)) = 1

/-- **Quasirandom functions for a dictatorship test.** Let $T$ be a dictatorship test with labels
in $A$ and $k$ queries, with weights $w_j$ and column distributions $\mu_j$, and let
$\tau \in \mathbb{R}$ and $\delta \in [0, 1]$. A function $F$ mapping each $z \in A^R$ to a
probability distribution $F(z)$ on $A$ is $(\tau, \delta)$-quasirandom for $T$ if for every $j$
with $w_j > 0$, every position $p < k$ and every coordinate $i < R$,
$\sum_{a \in A} \mathrm{Inf}_i(T_{1-\delta} F_a) \le \tau$, where $F_a(z) = F(z)(a)$, and the noise
operator $T_{1-\delta}$ (`PMF.noiseOp`) and the influence $\mathrm{Inf}_i$ (`PMF.influence`) are
taken with respect to the marginal of $\mu_j$ at position $p$.

Source: A. Bhangale, S. Khot, D. Minzer, "On approximability of satisfiable k-CSPs: I", STOC
(2022), ECCC TR22-061; journal version: computational complexity 34 (2025), article 8,
Definition 2.21. -/
def IsQuasirandom (T : DictatorshipTest A k) (τ : ℝ) (δ : unitInterval) {R : ℕ}
    (F : (Fin R → A) → PMF A) : Prop :=
  ∀ j ∈ T.weight.support, ∀ (p : Fin k) (i : Fin R),
    ∑ a, ((T.column j).map fun y ↦ y p).influence i
      (((T.column j).map fun y ↦ y p).noiseOp (unitInterval.symm δ) fun z ↦ (F z a).toReal) ≤ τ

/-- **Soundness of a dictatorship test.** A dictatorship test $T$ for a predicate
$P \subseteq A^k$ has soundness $s$ if there are $\tau > 0$ and $\delta \in (0, 1]$ such that for
every $R$, every function $F$ mapping each $z \in A^R$ to a probability distribution on $A$ that is
$(\tau, \delta)$-quasirandom for $T$ has acceptance probability at most $s$.

Source: A. Bhangale, S. Khot, D. Minzer, "On approximability of satisfiable k-CSPs: I", STOC
(2022), ECCC TR22-061; journal version: computational complexity 34 (2025), article 8,
Section 2.3.2. -/
def HasSoundness (T : DictatorshipTest A k) (P : Set (Fin k → A)) (s : ℝ) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ ∃ δ : unitInterval, 0 < (δ : ℝ) ∧
    ∀ (R : ℕ) (F : (Fin R → A) → PMF A), T.IsQuasirandom τ δ F → T.acceptance P F ≤ s

end DictatorshipTest

end Cslib.Complexity.CSP
