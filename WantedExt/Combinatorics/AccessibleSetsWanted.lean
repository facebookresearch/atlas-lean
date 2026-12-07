/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import MathlibExt.Combinatorics.AccessibleSets
public import MathlibExt.Combinatorics.AccessibleSetsGrowth
public import MathlibExt.Combinatorics.AccessibleSetsQuotients
public import MathlibExt.Combinatorics.AccessibleSetsRecurrence
public import MathlibExt.Combinatorics.EvenFibonacciAccessibility
public import MathlibExt.Combinatorics.AccessibleSetsDegreeGrowth
public import MathlibExt.Combinatorics.FibonacciGapTwoColoring
public import MathlibExt.Combinatorics.AccessibleSetsRecurrenceAccessibilityEquivalences

/-!
# Accessible and large sets (statements)

Statement-only targets from Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25
(2025), Article A64. The theorem `recurrence_accessibility_equivalences` from this source is proved
in `MathlibExt.Combinatorics.AccessibleSetsRecurrenceAccessibilityEquivalences`. Colorings are maps
`ℕ+ → Fin r` (the paper's `ℕ` is the positive integers), `D`-diffsequences are integer sequences
with consecutive differences in `D`, and minimal systems are compact metric spaces with a
homeomorphism admitting no proper nonempty closed invariant set.
The colorings here are of `ℕ+`, unlike `MathlibExt.Combinatorics.PrimeTwoAccessibilityWanted`,
whose `IsRAccessible` colors all of `ℕ`.
-/

namespace MetaMathlibExt

@[expose] public section


/-- **2-large sets contain multiples of every positive integer.** Every $2$-large set $D$ of
positive integers contains a multiple of each positive integer $m$.

Source: Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
        Theorem 2. -/
public theorem_wanted two_large_contains_multiples (D : Set ℕ) (h : IsRLarge 2 D) :
    ∀ m : ℕ, 0 < m → ∃ d ∈ D, m ∣ d

/-- **Finite removal preserves $r$-largeness.** Let $r \ge 2$. If a set
$D \subseteq \mathbb{N}$ is $r$-large and $F \subseteq \mathbb{N}$ is finite, then $D \setminus F$
is $r$-large.

The source states this for every $r$, but it fails for $r = 1$: $D = F = \{1\}$ is a
counterexample, since $\{1\}$ is $1$-large and $\emptyset$ is not.

Source: Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
        Theorem 3. -/
public theorem_wanted rLarge_sdiff_finite (r : ℕ) (D F : Set ℕ) (hr : 2 ≤ r)
    (hD : IsRLarge r D) (hF : F.Finite) :
    IsRLarge r (D \ F)


/-- **Dilates of a finite union of lacunary sets stay away from the integers.** Let $\ell \ge 1$
and let $S_0, \dots, S_{\ell-1} \subseteq \mathbb{N}$ be lacunary sets with union
$S = \bigcup_i S_i$. Then there are real numbers $\alpha$ and $\varepsilon > 0$ such that the
infimum over $s \in S$ of the distance $|\alpha s - \operatorname{round}(\alpha s)|$ from
$\alpha s$ to its nearest integer $\operatorname{round}(\alpha s)$ equals $\varepsilon$.

Source: Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
        Theorem 6. -/
public theorem_wanted lacunary_union_avoids_integers (ℓ : ℕ) (hℓ : 0 < ℓ)
    (S : Fin ℓ → Set ℕ) (hS : ∀ i, IsLacunarySet (S i)) :
    ∃ α ε : ℝ, 0 < ε ∧
      sInf ((fun s : ℕ => |α * (s : ℝ) - round (α * (s : ℝ))|) '' (⋃ i, S i)) = ε

/-- **Finite unions of lacunary sets are not 2-large.** For every $n \ge 1$ and all lacunary sets
$D_1, \dots, D_n$, the union $D_1 \cup \dots \cup D_n$ is not 2-large.

Source: Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
        Theorem 8. -/
public theorem_wanted finite_union_lacunary_not_two_large (n : ℕ) (hn : 0 < n)
    (D : Fin n → Set ℕ) (hD : ∀ i, IsLacunarySet (D i)) :
    ¬ IsRLarge 2 (⋃ i, D i)

/-- **Positive values of a polynomial vanishing at zero form a large set.** Let $p$ be a
polynomial with integer coefficients, positive leading coefficient and $p(0) = 0$. Then the set
of positive integers $d$ such that $p(n) = d$ for some positive integer $n$ is large.

Source: Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
        Theorem 9. -/
public theorem_wanted polynomial_range_large (p : Polynomial ℤ)
    (hlead : 0 < p.leadingCoeff) (hzero : p.eval 0 = 0) :
    IsLarge {d : ℕ | 0 < d ∧ ∃ n : ℕ+, p.eval (n : ℤ) = (d : ℤ)}

/-- **Furstenberg–Weiss correspondence for translation-invariant families.** Let $\mathcal{A}$ be
a collection of finite sets of integers that is closed under translation, that is,
$A + t \in \mathcal{A}$ for all $A \in \mathcal{A}$ and $t \in \mathbb{Z}$, and let $r \ge 1$.
For a homeomorphism $T$ and an integer $a$, write $T^{-a}(U)$ for the preimage of $U$ under the
$a$-th power of $T$. Then the following three conditions are equivalent: (a) for every coloring
of $\mathbb{Z}$ with $r$ colors there are a color $i$ and a set $A \in \mathcal{A}$ all of whose
elements have color $i$; (b) for every nonempty compact metric space $X$, every homeomorphism
$T$ of $X$ and every cover of $X$ by $r$ open sets $U_1, \dots, U_r$, there are $i$ and
$A \in \mathcal{A}$ such that $\bigcap_{a \in A} T^{-a}(U_i)$ is nonempty; (c) the same holds
for every nonempty compact metric space $X$, every minimal homeomorphism $T$ of $X$ and every
cover of $X$ by $r$ clopen sets $U_1, \dots, U_r$.

Source: Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
        Lemma 1. -/
public theorem_wanted furstenberg_weiss_correspondence
    (𝒜 : Set (Finset ℤ))
    (htrans : ∀ A ∈ 𝒜, ∀ t : ℤ, A.image (fun a => a + t) ∈ 𝒜)
    (r : ℕ) (hr : 1 ≤ r) :
    ((∀ c : ℤ → Fin r, ∃ i : Fin r, ∃ A ∈ 𝒜, ∀ a ∈ A, c a = i) ↔
      (∀ (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
        (T : X ≃ₜ X)
        (U : Fin r → Set X),
        (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
          ∃ i : Fin r, ∃ A ∈ 𝒜,
            (⋂ a : A, iteratePreimage T (a : ℤ) (U i)).Nonempty)) ∧
    ((∀ (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
        (T : X ≃ₜ X)
        (U : Fin r → Set X),
        (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
          ∃ i : Fin r, ∃ A ∈ 𝒜,
            (⋂ a : A, iteratePreimage T (a : ℤ) (U i)).Nonempty) ↔
      (∀ (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
        (T : X ≃ₜ X),
        IsMinimalSystem T → ∀ U : Fin r → Set X,
        (∀ i, IsClopen (U i)) → (∀ x, ∃ i, x ∈ U i) →
          ∃ i : Fin r, ∃ A ∈ 𝒜,
            (⋂ a : A, iteratePreimage T (a : ℤ) (U i)).Nonempty))

end

end MetaMathlibExt
