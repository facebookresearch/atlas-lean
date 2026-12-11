/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Sifting by a set with bounded reciprocal sum (Erdős Problem 784)

Erdős Problem 784: let `C > 0`. Is there `c > 0` (depending on `C`) such that, for all sufficiently
large `x`, every `A ⊆ [1, x]` with `∑_{n ∈ A} 1/n ≤ C` satisfies `#{m ≤ x : a ∤ m for all a ∈ A} ≫ x
/ (log x)^c`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace MathlibExt.NumberTheory.SmallSieveReciprocalSumErdosProblem784Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #784, https://www.erdosproblems.com/784 (status
SOLVED). UnsolvedMath record UM-30007032 (`EP-784`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

As erdosproblems.com/784 notes, `A = {1}` makes the answer trivially no for `C ≥ 1`, and `1 ∉ A` is
intended: `A ⊆ {2, …, x}`. The implied constant `κ` may depend on `C` and `c`; `x` is a natural
number and the logarithm natural. The answer depends on `C`: one target for `0 < C ≤ 1` (holds for
every such `C`) and one for `C > 1` (fails for every such `C`, stated as the refutation of 'some `C
> 1` works'). formal-conjectures has no statement of this problem.
-/

open Classical in
/-- The number of `m ∈ {1, …, x}` divisible by no element of `A`. -/
noncomputable def unsiftedCount (A : Finset ℕ) (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun m => ∀ a ∈ A, ¬ a ∣ m).card

/-- The bound asked for at reciprocal-sum level `C`: some `c > 0` and `κ > 0` satisfy
`#{m ≤ x : a ∤ m for all a ∈ A} ≥ κ x / (log x)^c` for all large `x` and every
`A ⊆ {2, …, x}` with `∑_{a ∈ A} 1/a ≤ C`. -/
def SieveLowerBound (C : ℝ) : Prop :=
  ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ᶠ x : ℕ in Filter.atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 2 x →
    ∑ a ∈ A, (1 : ℝ) / a ≤ C → κ * x / Real.log x ^ c ≤ unsiftedCount A x

/-- Erdős Problem 784 for `0 < C ≤ 1`. -/
def sieveLowerBoundSmallReciprocalSum : Prop :=
  ∀ C : ℝ, 0 < C → C ≤ 1 → SieveLowerBound C

/-- Erdős Problem 784 for some `C > 1`. -/
def sieveLowerBoundLargeReciprocalSum : Prop :=
  ∃ C : ℝ, 1 < C ∧ SieveLowerBound C

/--
**Sifting by a set with reciprocal sum at most one leaves many integers.**
The sieve bound holds at every level $0 < C \le 1$, where for a real $C$, the sieve bound at level
$C$ holds when there are $c > 0$ and $\kappa > 0$ such that for all sufficiently large $x$ and every
$A \subseteq \{2, \dots, x\}$ with $\sum_{a \in A} 1/a \le C$, at least $\kappa x/(\log x)^c$
integers $m \in \{1, \dots, x\}$ are divisible by no element of $A$.

It asserts, for $A \subseteq \{2, \ldots, x\}$, the proposition [Erdős Problem 784 for reciprocal
sums at most one](sieve-lower-bound-small-reciprocal-sum.md) (Problem 784 is posed for
$A \subseteq [1, x]$).

Sources:
- T. F. Bloom, Erdős Problems, Problem #784, https://www.erdosproblems.com/784 (page read 11
  December 2026, in a stored copy of 28 November 2026; records: "Together these answer the given
  question (positively for $0<C\leq 1$ [...]).").
- I. Z. Ruzsa, On the small sieve. II. Sifting by composite numbers, J. Number Theory (1982),
  260–268.
- E. Saias, Applications des entiers à diviseurs denses, Acta Arith. (1998), 225–240.
- A. Weingartner, The Schinzel–Szekeres function, Res. Number Theory (2025), Paper No. 63,
  arXiv:2310.13038, https://arxiv.org/abs/2310.13038.
-/
public theorem_wanted sieveLowerBoundSmallReciprocalSum_holds : sieveLowerBoundSmallReciprocalSum

/--
**Sifting by a set with reciprocal sum above one can leave few integers.**
It is not the case that the sieve bound holds at some level $C > 1$, where for a real $C$, the sieve
bound at level $C$ holds when there are $c > 0$ and $\kappa > 0$ such that for all sufficiently
large $x$ and every $A \subseteq \{2, \dots, x\}$ with $\sum_{a \in A} 1/a \le C$, at least
$\kappa x/(\log x)^c$ integers $m \in \{1, \dots, x\}$ are divisible by no element of $A$.

It asserts, for $A \subseteq \{2, \ldots, x\}$, the negation of the proposition [Erdős Problem 784
for reciprocal sums above one](sieve-lower-bound-large-reciprocal-sum.md) (Problem 784 is posed for
$A \subseteq [1, x]$).

Sources:
- T. F. Bloom, Erdős Problems, Problem #784, https://www.erdosproblems.com/784 (page read 11
  December 2026, in a stored copy of 28 November 2026; records: "For fixed $C>1$ Ruzsa answered this
  question in the negative.").
- I. Z. Ruzsa, On the small sieve. II. Sifting by composite numbers, J. Number Theory (1982),
  260–268.
- E. Saias, Applications des entiers à diviseurs denses, Acta Arith. (1998), 225–240.
- A. Weingartner, The Schinzel–Szekeres function, Res. Number Theory (2025), Paper No. 63,
  arXiv:2310.13038, https://arxiv.org/abs/2310.13038.
-/
public theorem_wanted sieveLowerBoundLargeReciprocalSum_refuted :
    ¬ sieveLowerBoundLargeReciprocalSum

end MathlibExt.NumberTheory.SmallSieveReciprocalSumErdosProblem784Wanted
