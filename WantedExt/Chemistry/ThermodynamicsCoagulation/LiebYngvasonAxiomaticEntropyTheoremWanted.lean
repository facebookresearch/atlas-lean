/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # The Lieb–Yngvason axiomatic entropy theorem -/

@[expose] public section

namespace WantedExt.Chemistry.ThermodynamicsCoagulation

open Filter Topology

/-- **Compound states of the multiple scaled copies of a state space.** A state
$(t_1 X_1, \dots, t_N X_N)$ of a multiple scaled copy
$\Gamma^{(t_1)} \times \dots \times \Gamma^{(t_N)}$ of a state space $\Gamma$ is encoded as the
finite multiset of its factors $(t_i, X_i)$ with $t_i \in \mathbb{R}$ and $X_i \in \Gamma$, each
standing for the scaled state $t_i X_i$; a multiset identifies products that differ only by the
order of their factors. A multiset is a compound state when it is nonempty and every scale factor
$t_i$ is positive. The composition $(X, Y)$ of two compound states is their multiset sum, and the
scaled state $t X$ multiplies every scale factor of $X$ by $t$, following the convention
$s(tX) = (st)X$.

Source: E. H. Lieb and J. Yngvason, *The physics and mathematics of the second law of
thermodynamics*, Physics Reports 310 (1999), no. 1, 1–96,
https://doi.org/10.1016/s0370-1573(98)00082-9, arXiv:cond-mat/9708200, Sec. II.D (multiple scaled
copies); section numbers as in the arXiv version. The multiset encoding is part of this
formalization. -/
def IsCompoundState {Γ : Type*} (X : Multiset (ℝ × Γ)) : Prop :=
  X ≠ 0 ∧ ∀ p ∈ X, 0 < p.1

/-- **The Lieb–Yngvason axioms A1–A6.** A relation $X \prec Y$, read as: $Y$ is adiabatically
accessible from $X$, on the compound states of a state space $\Gamma$, encoded as nonempty multisets
of factors $(t, X)$ with positive scale factors $t$, satisfies the axioms when, for all compound
states named, where $X \sim Y$ means that $X \prec Y$ and $Y \prec X$, the composition $(X, Y)$ is
the multiset sum and $t X$ multiplies every scale factor of $X$ by $t$:

* (A1) reflexivity: $X \prec X$;
* (A2) transitivity: $X \prec Y$ and $Y \prec Z$ imply $X \prec Z$;
* (A3) consistency: $X \prec X'$ and $Y \prec Y'$ imply $(X, Y) \prec (X', Y')$;
* (A4) scaling invariance: $X \prec Y$ implies $t X \prec t Y$ for every $t > 0$;
* (A5) splitting and recombination: $X \sim ((1 - s) X, s X)$ for every $0 < s < 1$;
* (A6) stability: if $(X, \varepsilon_k Z_0) \prec (Y, \varepsilon_k Z_1)$ for every term of a
  sequence $(\varepsilon_k)$ of positive reals tending to $0$, then $X \prec Y$.

Source: E. H. Lieb and J. Yngvason, *The physics and mathematics of the second law of
thermodynamics*, Physics Reports 310 (1999), no. 1, 1–96,
https://doi.org/10.1016/s0370-1573(98)00082-9, arXiv:cond-mat/9708200, Sec. II.C, axioms A1–A6;
section numbers as in the arXiv version. -/
structure LiebYngvasonAxioms {Γ : Type*} (prec : Multiset (ℝ × Γ) → Multiset (ℝ × Γ) → Prop) :
    Prop where
  /-- (A1) reflexivity. -/
  refl : ∀ X, IsCompoundState X → prec X X
  /-- (A2) transitivity. -/
  trans : ∀ X Y Z, IsCompoundState X → IsCompoundState Y → IsCompoundState Z →
    prec X Y → prec Y Z → prec X Z
  /-- (A3) consistency. -/
  consistency : ∀ X X' Y Y', IsCompoundState X → IsCompoundState X' → IsCompoundState Y →
    IsCompoundState Y' → prec X X' → prec Y Y' → prec (X + Y) (X' + Y')
  /-- (A4) scaling invariance. -/
  scaling : ∀ X Y, IsCompoundState X → IsCompoundState Y → ∀ t : ℝ, 0 < t →
    prec X Y → prec (X.map fun p => (t * p.1, p.2)) (Y.map fun p => (t * p.1, p.2))
  /-- (A5) splitting and recombination. -/
  splitting : ∀ X, IsCompoundState X → ∀ s : ℝ, 0 < s → s < 1 →
    prec X ((X.map fun p => ((1 - s) * p.1, p.2)) + X.map fun p => (s * p.1, p.2)) ∧
      prec ((X.map fun p => ((1 - s) * p.1, p.2)) + X.map fun p => (s * p.1, p.2)) X
  /-- (A6) stability. -/
  stability : ∀ X Y Z₀ Z₁, IsCompoundState X → IsCompoundState Y → IsCompoundState Z₀ →
    IsCompoundState Z₁ → ∀ ε : ℕ → ℝ, (∀ k, 0 < ε k) → Tendsto ε atTop (𝓝 0) →
      (∀ k, prec (X + Z₀.map fun p => (ε k * p.1, p.2)) (Y + Z₁.map fun p => (ε k * p.1, p.2))) →
        prec X Y

/-- **The comparison hypothesis on every multiple scaled copy.** A relation $\prec$ on the
compound states of $\Gamma$ satisfies the comparison hypothesis on every multiple scaled copy
$\Gamma^{(t_1)} \times \dots \times \Gamma^{(t_N)}$ of $\Gamma$ when any two compound states with
the same multiset of scale factors $t_1, \dots, t_N$ are comparable: $X \prec Y$ or $Y \prec X$.

Source: E. H. Lieb and J. Yngvason, *The physics and mathematics of the second law of
thermodynamics*, Physics Reports 310 (1999), no. 1, 1–96,
https://doi.org/10.1016/s0370-1573(98)00082-9, arXiv:cond-mat/9708200, Sec. II.C, definition of
CH; section numbers as in the arXiv version. -/
def ComparisonHypothesis {Γ : Type*} (prec : Multiset (ℝ × Γ) → Multiset (ℝ × Γ) → Prop) :
    Prop :=
  ∀ X Y, IsCompoundState X → IsCompoundState Y → X.map Prod.fst = Y.map Prod.fst →
    prec X Y ∨ prec Y X

/-- **Entropy functions of a relation on compound states.** A function $S : \Gamma \to \mathbb{R}$
is an entropy function for a relation $\prec$ on the compound states of $\Gamma$ when, for all
compound states $(t_1 X_1, \dots, t_N X_N)$ and $(t'_1 Y_1, \dots, t'_M Y_M)$ with
$t_1 + \dots + t_N = t'_1 + \dots + t'_M$,

$$(t_1 X_1, \dots, t_N X_N) \prec (t'_1 Y_1, \dots, t'_M Y_M) \iff
\sum_{i=1}^N t_i S(X_i) \le \sum_{j=1}^M t'_j S(Y_j).$$

Source: E. H. Lieb and J. Yngvason, *The physics and mathematics of the second law of
thermodynamics*, Physics Reports 310 (1999), no. 1, 1–96,
https://doi.org/10.1016/s0370-1573(98)00082-9, arXiv:cond-mat/9708200, Sec. II.D, Theorem 2.2,
statement (2), eq. (2.10), and the definition after it; numbering as in the arXiv version. -/
def IsEntropyFor {Γ : Type*} (prec : Multiset (ℝ × Γ) → Multiset (ℝ × Γ) → Prop) (S : Γ → ℝ) :
    Prop :=
  ∀ X Y, IsCompoundState X → IsCompoundState Y →
    (X.map Prod.fst).sum = (Y.map Prod.fst).sum →
      (prec X Y ↔ (X.map fun p => p.1 * S p.2).sum ≤ (Y.map fun p => p.1 * S p.2).sum)

/-- **The reference comparison of the canonical entropy.** For states $X_0, X_1, X \in \Gamma$ and
a real parameter $s$, the comparison $((1 - s) X_0, s X_1) \prec X$, read for $s \notin (0, 1)$
by dropping a factor with coefficient $0$ and moving a factor with negative coefficient to the
other side of $\prec$ with the opposite sign:

* $s < 0$: $(1 - s) X_0 \prec (X, (-s) X_1)$;
* $s = 0$: $X_0 \prec X$;
* $0 < s < 1$: $((1 - s) X_0, s X_1) \prec X$;
* $s = 1$: $X_1 \prec X$;
* $s > 1$: $s X_1 \prec (X, (s - 1) X_0)$.

Source: E. H. Lieb and J. Yngvason, *The physics and mathematics of the second law of
thermodynamics*, Physics Reports 310 (1999), no. 1, 1–96,
https://doi.org/10.1016/s0370-1573(98)00082-9, arXiv:cond-mat/9708200, Sec. II.D, the
generalized ordering (2.11) and eq. (2.12); numbering as in the arXiv version. -/
def referenceComparison {Γ : Type*}
    (prec : Multiset (ℝ × Γ) → Multiset (ℝ × Γ) → Prop) (X₀ X₁ : Γ) (s : ℝ) (X : Γ) : Prop :=
  if s < 0 then prec {(1 - s, X₀)} ({(1, X)} + {(-s, X₁)})
  else if s = 0 then prec {(1, X₀)} {(1, X)}
  else if s < 1 then prec {(1 - s, X₀), (s, X₁)} {(1, X)}
  else if s = 1 then prec {(1, X₁)} {(1, X)}
  else prec {(s, X₁)} ({(1, X)} + {(s - 1, X₀)})

/-- **The Lieb–Yngvason entropy theorem (existence and uniqueness).** Let $\prec$ be a relation on
the compound states of a state space $\Gamma$ that satisfies the axioms A1–A6 and the comparison
hypothesis on every multiple scaled copy of $\Gamma$, and let $X_0, X_1 \in \Gamma$ with
$X_0 \prec X_1$ and not $X_1 \prec X_0$. Then:

1. the canonical entropy
   $S(X) = \sup \{s \in \mathbb{R} : ((1 - s) X_0, s X_1) \prec X\}$, with the comparison read
   for $s \notin (0, 1)$ by dropping a factor with coefficient $0$ and moving a factor with
   negative coefficient to the other side, is an entropy function for $\prec$: whenever
   $t_1 + \dots + t_N = t'_1 + \dots + t'_M$ with all scale factors positive,
   $(t_1 X_1, \dots, t_N X_N) \prec (t'_1 Y_1, \dots, t'_M Y_M)$ if and only if
   $\sum_i t_i S(X_i) \le \sum_j t'_j S(Y_j)$;
2. if $S$ is an entropy function for $\prec$, then a function $S' : \Gamma \to \mathbb{R}$ is an
   entropy function for $\prec$ if and only if $S' = a S + B$ for constants $a > 0$ and
   $B \in \mathbb{R}$.

The supremum is that of the real numbers, which is $0$ for a set that is empty or unbounded
above.

Source: E. H. Lieb and J. Yngvason, *The physics and mathematics of the second law of
thermodynamics*, Physics Reports 310 (1999), no. 1, 1–96,
https://doi.org/10.1016/s0370-1573(98)00082-9, arXiv:cond-mat/9708200, Sec. II.D, Theorem 2.2,
the canonical entropy (2.14), Lemma 2.1 and Theorem 2.3; numbering as in the arXiv version. -/
public theorem_wanted liebYngvason_entropy_exists_unique {Γ : Type*}
    (prec : Multiset (ℝ × Γ) → Multiset (ℝ × Γ) → Prop) (hA : LiebYngvasonAxioms prec)
    (hCH : ComparisonHypothesis prec) (X₀ X₁ : Γ) (h₀₁ : prec {(1, X₀)} {(1, X₁)})
    (h₁₀ : ¬ prec {(1, X₁)} {(1, X₀)}) :
    IsEntropyFor prec (fun X => sSup {s : ℝ | referenceComparison prec X₀ X₁ s X}) ∧
    ∀ S S' : Γ → ℝ, IsEntropyFor prec S →
      (IsEntropyFor prec S' ↔ ∃ a B : ℝ, 0 < a ∧ ∀ X, S' X = a * S X + B)

/-- **The Lieb–Yngvason entropy theorem (converse).** Let $\prec$ be a relation on the compound
states of a state space $\Gamma$ that relates only compound states of equal total scale
($X \prec Y$ implies $t_1 + \dots + t_N = t'_1 + \dots + t'_M$ for
$X = (t_1 X_1, \dots, t_N X_N)$ and $Y = (t'_1 Y_1, \dots, t'_M Y_M)$), and let $S$ be an entropy
function for $\prec$. Then $\prec$ satisfies the axioms A1–A6 and the comparison hypothesis on
every multiple scaled copy of $\Gamma$.

The cited source does not state the hypothesis that $\prec$ relates only compound states of
equal total scale; it is part of the statement to prove.

Source: E. H. Lieb and J. Yngvason, *The physics and mathematics of the second law of
thermodynamics*, Physics Reports 310 (1999), no. 1, 1–96,
https://doi.org/10.1016/s0370-1573(98)00082-9, arXiv:cond-mat/9708200, Sec. II.D, Theorem 2.2,
(2) implies (1); numbering as in the arXiv version. -/
public theorem_wanted liebYngvason_axioms_of_entropy {Γ : Type*}
    (prec : Multiset (ℝ × Γ) → Multiset (ℝ × Γ) → Prop) (S : Γ → ℝ)
    (hscale : ∀ X Y, IsCompoundState X → IsCompoundState Y → prec X Y →
      (X.map Prod.fst).sum = (Y.map Prod.fst).sum)
    (hS : IsEntropyFor prec S) :
    LiebYngvasonAxioms prec ∧ ComparisonHypothesis prec

end WantedExt.Chemistry.ThermodynamicsCoagulation
