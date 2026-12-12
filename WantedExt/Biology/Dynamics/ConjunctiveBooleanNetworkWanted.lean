/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Order.Interval.Finset.Nat

/-! # Limit cycles of conjunctive Boolean networks from the loop number

A conjunctive Boolean network updates each node to the conjunction of the nodes feeding it. Its
dynamics is read off its dependency graph: the height is the exponent of the graph's adjacency
matrix, the period divides the graph's loop number, and for a strongly connected graph of loop
number $c$ the states of exact period $m \mid c$ are counted by an inclusion–exclusion over the
prime divisors of $m$.
-/

@[expose] public section

namespace WantedExt.Biology.Dynamics.ConjunctiveBooleanNetworkWanted

open Finset

variable {n : ℕ}

/-- The update map of a conjunctive Boolean network: node $i$ becomes the conjunction of the
nodes $j$ with an arc $j \to i$, so `step A u i = true` exactly when `u j = true` for every `j`
with `A i j = true`. The relation `A i j` means that $x_j$ occurs in $f_i$, that is, that the
dependency graph has an arc $j \to i$.

Source: A. S. Jarrah, R. Laubenbacher and A. Veliz-Cuba, "The dynamics of conjunctive and
disjunctive Boolean network models", *Bulletin of Mathematical Biology* 72 (2010), 1425–1447,
https://doi.org/10.1007/s11538-010-9501-z; numbering as in arXiv:0805.0275, Section 1. -/
def step (A : Fin n → Fin n → Bool) (u : Fin n → Bool) (i : Fin n) : Bool :=
  decide (∀ j, A i j = true → u j = true)

/-- The update map of a disjunctive Boolean network: node $i$ becomes the disjunction of the
nodes feeding it.

Source: A. S. Jarrah, R. Laubenbacher and A. Veliz-Cuba, "The dynamics of conjunctive and
disjunctive Boolean network models", *Bulletin of Mathematical Biology* 72 (2010), 1425–1447,
https://doi.org/10.1007/s11538-010-9501-z; numbering as in arXiv:0805.0275, Section 1. -/
def disjStep (A : Fin n → Fin n → Bool) (u : Fin n → Bool) (i : Fin n) : Bool :=
  decide (∃ j, A i j = true ∧ u j = true)

/-- The Boolean matrix product $(A \otimes B)_{ik} = \bigvee_j (A_{ij} \wedge B_{jk})$. -/
def boolMul (A B : Fin n → Fin n → Bool) (i k : Fin n) : Bool :=
  decide (∃ j, A i j = true ∧ B j k = true)

/-- The Boolean matrix power $A^s$, with $A^0$ the identity matrix. -/
def boolPow (A : Fin n → Fin n → Bool) : ℕ → Fin n → Fin n → Bool
  | 0 => fun i j => decide (i = j)
  | s + 1 => boolMul A (boolPow A s)

/-- A directed walk of length $\ell$ from $u$ to $v$ in the dependency graph: a list of arcs
$u = w_0 \to w_1 \to \dots \to w_\ell = v$, each arc being `A w_{t+1} w_t = true`, in the
direction $j \to i$ that `A i j` records. -/
def IsWalk (A : Fin n → Fin n → Bool) (u v : Fin n) (w : ℕ → Fin n) (ℓ : ℕ) : Prop :=
  w 0 = u ∧ w ℓ = v ∧ ∀ t < ℓ, A (w (t + 1)) (w t) = true

/-- The dependency graph is strongly connected: every ordered pair of nodes is joined by a
directed walk of positive length. -/
def IsStronglyConnected (A : Fin n → Fin n → Bool) : Prop :=
  ∀ u v : Fin n, ∃ w ℓ, 0 < ℓ ∧ IsWalk A u v w ℓ

/-- The lengths of the directed cycles of the dependency graph: the positive $\ell$ for which
some node has a closed walk of length $\ell$ through it that repeats no node before returning
(the source's simple cycles).

Source: A. S. Jarrah, R. Laubenbacher and A. Veliz-Cuba, "The dynamics of conjunctive and
disjunctive Boolean network models", *Bulletin of Mathematical Biology* 72 (2010), 1425–1447,
https://doi.org/10.1007/s11538-010-9501-z; numbering as in arXiv:0805.0275, Definition 2.4. -/
def cycleLengths (A : Fin n → Fin n → Bool) : Set ℕ :=
  {ℓ | 0 < ℓ ∧ ∃ v w, IsWalk A v v w ℓ ∧ ∀ s < ℓ, ∀ t < s, w s ≠ w t}

/-- The loop number of a strongly connected dependency graph: a positive $c$ that divides every
cycle length and is divisible by every common divisor of them, that is, the greatest common
divisor of the lengths of its directed cycles.

Source: A. S. Jarrah, R. Laubenbacher and A. Veliz-Cuba, "The dynamics of conjunctive and
disjunctive Boolean network models", *Bulletin of Mathematical Biology* 72 (2010), 1425–1447,
https://doi.org/10.1007/s11538-010-9501-z; numbering as in arXiv:0805.0275, Definition 2.4
(first sentence). -/
def IsLoopNumber (A : Fin n → Fin n → Bool) (c : ℕ) : Prop :=
  0 < c ∧ (∀ ℓ ∈ cycleLengths A, c ∣ ℓ) ∧ ∀ d, (∀ ℓ ∈ cycleLengths A, d ∣ ℓ) → d ∣ c

/-- The node $v$ lies on a directed cycle: some closed walk through it has positive length. The
nodes on cycles are exactly those of the nontrivial strongly connected components. -/
def OnCycle (A : Fin n → Fin n → Bool) (v : Fin n) : Prop :=
  ∃ w ℓ, 0 < ℓ ∧ IsWalk A v v w ℓ

/-- The loop number of the strongly connected component of a node $v$ that lies on a cycle: the
greatest common divisor of the lengths of the closed walks through $v$, which is the greatest
common divisor of the lengths of the directed cycles of its component. -/
def IsComponentLoopNumber (A : Fin n → Fin n → Bool) (v : Fin n) (c : ℕ) : Prop :=
  0 < c ∧ (∀ ℓ w, 0 < ℓ → IsWalk A v v w ℓ → c ∣ ℓ) ∧
    ∀ d, (∀ ℓ w, 0 < ℓ → IsWalk A v v w ℓ → d ∣ ℓ) → d ∣ c

/-- The loop number of an arbitrary dependency graph: the least common multiple of the loop
numbers of its nontrivial strongly connected components (`IsComponentLoopNumber` at the nodes
that lie on a cycle), and $1$ when it has none, as the least common multiple of no numbers.

Source: A. S. Jarrah, R. Laubenbacher and A. Veliz-Cuba, "The dynamics of conjunctive and
disjunctive Boolean network models", *Bulletin of Mathematical Biology* 72 (2010), 1425–1447,
https://doi.org/10.1007/s11538-010-9501-z; numbering as in arXiv:0805.0275, Definition 2.4
(last sentence). -/
def IsGeneralLoopNumber (A : Fin n → Fin n → Bool) (c : ℕ) : Prop :=
  ∃ p : Fin n → ℕ, (∀ v, OnCycle A v → IsComponentLoopNumber A v (p v)) ∧
    (∀ v, ¬ OnCycle A v → p v = 1) ∧
    0 < c ∧ (∀ v, p v ∣ c) ∧ ∀ d, 0 < d → (∀ v, p v ∣ d) → c ∣ d

/-- The exponent of the dependency graph with loop number $c$: the least $k$ with
$A^{k + c} = A^k$.

The source's Definition 2.6 asks for the least *positive* $k$. The least $k \ge 0$ is taken
here, so that a network whose matrix satisfies $A^c = A^0$ has exponent $0$, matching its height:
such a network is a permutation of the states, every state is periodic, and the height is $0$.

Source: A. S. Jarrah, R. Laubenbacher and A. Veliz-Cuba, "The dynamics of conjunctive and
disjunctive Boolean network models", *Bulletin of Mathematical Biology* 72 (2010), 1425–1447,
https://doi.org/10.1007/s11538-010-9501-z; numbering as in arXiv:0805.0275, Definition 2.6. -/
def IsExponent (A : Fin n → Fin n → Bool) (c k : ℕ) : Prop :=
  boolPow A (k + c) = boolPow A k ∧ ∀ k', boolPow A (k' + c) = boolPow A k' → k ≤ k'

/-- The height of the network: the least $s$ such that $f^s(u)$ is periodic for every state $u$.

Source: A. S. Jarrah, R. Laubenbacher and A. Veliz-Cuba, "The dynamics of conjunctive and
disjunctive Boolean network models", *Bulletin of Mathematical Biology* 72 (2010), 1425–1447,
https://doi.org/10.1007/s11538-010-9501-z; numbering as in arXiv:0805.0275, Section 1
(height). -/
def IsHeight (f : (Fin n → Bool) → Fin n → Bool) (s : ℕ) : Prop :=
  (∀ u, f^[s] u ∈ Function.periodicPts f) ∧
    ∀ s', (∀ u, f^[s'] u ∈ Function.periodicPts f) → s ≤ s'

/-- The period of the network: the least common multiple of the lengths of its limit cycles,
that is, a positive $p$ divisible by the minimal period of every periodic state and dividing
every such common multiple.

Source: A. S. Jarrah, R. Laubenbacher and A. Veliz-Cuba, "The dynamics of conjunctive and
disjunctive Boolean network models", *Bulletin of Mathematical Biology* 72 (2010), 1425–1447,
https://doi.org/10.1007/s11538-010-9501-z; numbering as in arXiv:0805.0275, Section 1
(period). -/
def IsPeriod (f : (Fin n → Bool) → Fin n → Bool) (p : ℕ) : Prop :=
  0 < p ∧ (∀ u ∈ Function.periodicPts f, Function.minimalPeriod f u ∣ p) ∧
    ∀ q, 0 < q → (∀ u ∈ Function.periodicPts f, Function.minimalPeriod f u ∣ q) → p ∣ q

open Classical in
/-- The states of exact period $m$: the periodic states whose minimal period is $m$.

Source: A. S. Jarrah, R. Laubenbacher and A. Veliz-Cuba, "The dynamics of conjunctive and
disjunctive Boolean network models", *Bulletin of Mathematical Biology* 72 (2010), 1425–1447,
https://doi.org/10.1007/s11538-010-9501-z; numbering as in arXiv:0805.0275, Section 3
(the set $A(m)$, before Theorem 3.8). -/
noncomputable def exactPeriodStates (f : (Fin n → Bool) → Fin n → Bool) (m : ℕ) :
    Finset (Fin n → Bool) :=
  univ.filter fun u => u ∈ Function.periodicPts f ∧ Function.minimalPeriod f u = m

open Classical in
/-- The limit cycles of length $m$: the orbits $\{u, f(u), \dots, f^{m-1}(u)\}$ of the states
$u$ of exact period $m$ (`exactPeriodStates`). -/
noncomputable def limitCycles (f : (Fin n → Bool) → Fin n → Bool) (m : ℕ) :
    Finset (Finset (Fin n → Bool)) :=
  (exactPeriodStates f m).image fun u => (range m).image fun t => f^[t] u

/-- **Limit cycles of conjunctive Boolean networks from the loop number.** For a conjunctive
network `step A` on $n$ nodes, with dependency graph given by `A` ($A_{ij}$ true when $x_j$
occurs in $f_i$):

1. **Duality.** The negation $u \mapsto \lnot u$ conjugates the disjunctive network `disjStep A`
   into the conjunctive network `step A`, so their phase spaces are isomorphic directed graphs.
2. **Matrix powers.** $A^s$ (`boolPow`) is the dependency matrix of $f^s$: for all $s$ and all
   states, `(step A)^[s] u i = true` exactly when `u j = true` for every `j` with
   `boolPow A s i j = true`. If $c$ is the loop number of the graph (`IsGeneralLoopNumber`, the
   least common multiple over its nontrivial strongly connected components, as the source
   defines it for an arbitrary graph) and $k$ the exponent (`IsExponent`), then $k$ is the height
   (`IsHeight`) and the period (`IsPeriod`) divides $c$.
3. **Strongly connected case.** Suppose the dependency graph is strongly connected with loop
   number $c$. If $c = 1$, the periodic states are exactly the two constant states, so the only
   limit cycles are the two fixed points. If $c > 1$ and $m \mid c$, then, writing $S$ for the
   set of prime divisors of $m$,
   $$|A(m)| = \sum_{T \subseteq S} (-1)^{|T|}\,2^{m / \prod_{p \in T} p},$$
   which is the source's sum over $i_1, \dots, i_r \in \{0, 1\}$; and the limit cycles of length
   $m$ (`limitCycles`, the orbits of those states) number $|A(m)|/m$, stated as
   $m \cdot |\mathrm{limitCycles}| = |A(m)|$.
4. **Height bounds.** In the strongly connected case with height $h$: $h \le (n-1)^2 + 1$ if
   $c = 1$, and $2ch \le \max\{2c(n-1),\ c(n^2 - 1) + 2n^2 - 6nc + 4c^2\}$ if $c > 1$, which is
   the source's bound $h \le \max\{n-1,\ (n^2-1)/2 + n^2/c - 3n + 2c\}$ multiplied by $2c > 0$.
   For every conjunctive network on $n$ nodes, $h \le 2n^2 - 3n + 2$. These three bounds are
   stated over $\mathbb{Z}$, so that no subtraction is truncated.

The source's Theorem 2.12, that the fraction of the $2^{n^2}$ conjunctive networks on $n$ nodes
whose dependency graph is strongly connected with loop number $1$ tends to $1$, is quoted there
from the combinatorics literature and is not stated here.

Source: A. S. Jarrah, R. Laubenbacher and A. Veliz-Cuba, "The dynamics of conjunctive and
disjunctive Boolean network models", *Bulletin of Mathematical Biology* 72 (2010), 1425–1447,
https://doi.org/10.1007/s11538-010-9501-z; numbering as in arXiv:0805.0275: Theorem 1.3
(duality), Proposition 2.2 and Corollary 2.3 (matrix powers), Definitions 2.4 and 2.6 and
Lemma 2.7 (loop number, exponent, height and period), Theorem 3.8 and Corollary 3.9 (the count
$|A(m)|$ and the number of cycles), Theorems 2.10 and 2.11 (height bounds). -/
public theorem_wanted conjunctive_limit_cycles (A : Fin n → Fin n → Bool) :
    (∀ u, disjStep A (fun i => !u i) = fun i => !step A u i) ∧
    ((∀ s u i, (step A)^[s] u i = decide (∀ j, boolPow A s i j = true → u j = true)) ∧
      ∀ c k, IsGeneralLoopNumber A c → IsExponent A c k →
        IsHeight (step A) k ∧ ∀ p, IsPeriod (step A) p → p ∣ c) ∧
    (∀ c, IsStronglyConnected A → IsLoopNumber A c →
      (c = 1 → ∀ u, u ∈ Function.periodicPts (step A) ↔
        (u = fun _ => false) ∨ (u = fun _ => true)) ∧
      (1 < c → ∀ m, m ∣ c → 0 < m →
        ((exactPeriodStates (step A) m).card : ℤ) =
            ∑ T ∈ m.primeFactors.powerset, (-1 : ℤ) ^ T.card * 2 ^ (m / ∏ p ∈ T, p) ∧
          (limitCycles (step A) m).card * m = (exactPeriodStates (step A) m).card)) ∧
    (∀ c h, IsStronglyConnected A → IsLoopNumber A c → IsHeight (step A) h →
      (c = 1 → (h : ℤ) ≤ ((n : ℤ) - 1) ^ 2 + 1) ∧
      (1 < c → 2 * (h : ℤ) * c ≤
        max (2 * ((n : ℤ) - 1) * c)
          (((n : ℤ) ^ 2 - 1) * c + 2 * (n : ℤ) ^ 2 - 6 * (n : ℤ) * c + 4 * (c : ℤ) ^ 2))) ∧
    ∀ h, IsHeight (step A) h → (h : ℤ) ≤ 2 * (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2

end WantedExt.Biology.Dynamics.ConjunctiveBooleanNetworkWanted
