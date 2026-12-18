/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.DAryCuckooHashing
public import Cslib.Probability.PMF
public import MathlibExt.Probability.MarkovChainConstruction
public import Mathlib.Probability.Process.HittingTime

/-!
# Random-walk insertion for d-ary cuckoo hashing

Random-walk insertion puts a key into a $d$-ary cuckoo hash table by a chain of evictions: the key
without a slot is written into a randomly chosen slot, the key that occupied that slot loses it
and is handled next, and the process stops once a key lands in an empty slot. This file describes
the process as a Markov chain on configurations, driven by a rule that chooses the random slot,
and defines its insertion time as the first time the chain is settled. It gives the condition
that a rule only chooses candidate slots, the rules of the uniform walk and of the walk without
immediate return, the condition defining free-slot-first rules, and the condition that a key is
new for a table.

The tables, keys, slots and hash functions are those of
`CSLibExt/Algorithms/Lean/DataStructures/DAryCuckooHashing.lean`: a table is a map from slots to
optional keys, and the $d$ hash functions are a family indexed by `Fin d`.

## References

* [T. Bell and A. Frieze, *O(1) Insertion for Random Walk d-ary Cuckoo Hashing up to the Load
  Threshold* (arXiv:2401.14394v4)][bell2024insertion]
* [S. Walzer, *Insertion Time of Random Walk Cuckoo Hashing below the Peeling Threshold*
  (arXiv:2202.05546v2)][walzer2022insertion]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.RandomWalkCuckooInsertion

open MeasureTheory ProbabilityTheory
open Cslib.Probability.PMF (uniformOfFinset uniformOfFintype)
open Cslib.Algorithms.Lean.DAryCuckooHashing (IsAssignment Represents)
open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)

/-- **Slot rule.** Let $U$ be a type of keys and $Y$ a type of slots. A table is a map $T$ that
gives each slot $y \in Y$ either a key $T(y) \in U$ or the empty marker $\bot$. A slot rule $\rho$
assigns a probability mass function $\rho(T, x, e)$ on $Y$ to every table $T$, every key
$x \in U$ and every $e \in Y \cup \{\bot\}$.

Source: derived here, after [T. Bell and A. Frieze, *O(1) Insertion for Random Walk d-ary Cuckoo
Hashing up to the Load Threshold* (arXiv:2401.14394v4, §1.1, p. 1)][bell2024insertion] and
[S. Walzer, *Insertion Time of Random Walk Cuckoo Hashing below the Peeling Threshold*
(arXiv:2202.05546v2, §1, p. 2, and Figure 1, p. 3)][walzer2022insertion]. -/
abbrev SlotRule (U Y : Type*) : Type _ :=
  (Y → Option U) → U → Option Y → PMF Y

/-- **Slot rule choosing candidate slots.** Let $U$ be a type of keys, $Y$ a type of slots, $d$ a
natural number and $h_i \colon U \to Y$ for $i$ in a set $[d]$ of $d$ indices. Let $\rho$ be a
slot rule: it assigns a probability mass function $\rho(T, x, e)$ on $Y$ to every table $T$ (a map
giving each slot of $Y$ a key of $U$ or the empty marker $\bot$), key $x \in U$ and
$e \in Y \cup \{\bot\}$. The rule $\rho$ chooses candidate slots for these functions when, for
every table $T$, key $x$ and $e$, every slot $y$ with $\rho(T, x, e)(y) > 0$ equals $h_i(x)$ for
some $i \in [d]$.

Source: derived here, after [T. Bell and A. Frieze, *O(1) Insertion for Random Walk d-ary Cuckoo
Hashing up to the Load Threshold* (arXiv:2401.14394v4, §1.1, p. 1)][bell2024insertion] and
[S. Walzer, *Insertion Time of Random Walk Cuckoo Hashing below the Peeling Threshold*
(arXiv:2202.05546v2, §1, p. 2, and Figure 1, p. 3)][walzer2022insertion]. -/
def IsCandidateRule {U Y : Type*} {d : ℕ} (h : Fin d → U → Y) (ρ : SlotRule U Y) : Prop :=
  ∀ (T : Y → Option U) (x : U) (e : Option Y), ∀ y ∈ (ρ T x e).support, ∃ i, h i x = y

/-- **Configuration of random-walk insertion.** Let $U$ be a type of keys and $Y$ a type of
slots, and let a table be a map $T$ that gives each slot $y \in Y$ either a key $T(y) \in U$ or
the empty marker $\bot$. A configuration is either pending, written $(T, x, e)$ and made of a
table $T$, a key $x \in U$ and an element $e \in Y \cup \{\bot\}$, or settled, written $[T]$ and
made of a table $T$.

Source: derived here, after [S. Walzer, *Insertion Time of Random Walk Cuckoo Hashing below the
Peeling Threshold* (arXiv:2202.05546v2, Figure 1, p. 3)][walzer2022insertion]. -/
inductive Configuration (U Y : Type*) where
  /-- **Pending configuration.** Let $U$ be a type of keys and $Y$ a type of slots. The pending
  configuration $(T, x, e)$ is made of a table $T$ (a map giving each slot of $Y$ a key of $U$ or
  the empty marker $\bot$), a key $x \in U$ and an element $e \in Y \cup \{\bot\}$.

  Source: derived here, after [S. Walzer, *Insertion Time of Random Walk Cuckoo Hashing below the
  Peeling Threshold* (arXiv:2202.05546v2, Figure 1, p. 3)][walzer2022insertion]. -/
  | pending (table : Y → Option U) (key : U) (evictedFrom : Option Y)
  /-- **Settled configuration.** Let $U$ be a type of keys and $Y$ a type of slots. The settled
  configuration $[T]$ is made of a table $T$, a map giving each slot of $Y$ a key of $U$ or the
  empty marker $\bot$.

  Source: derived here, after [S. Walzer, *Insertion Time of Random Walk Cuckoo Hashing below the
  Peeling Threshold* (arXiv:2202.05546v2, Figure 1, p. 3)][walzer2022insertion]. -/
  | settled (table : Y → Option U)

/-- **Placing a key into a slot.** Let $U$ be a type of keys and $Y$ a type of slots with
decidable equality. Let $T$ be a table (a map giving each slot of $Y$ a key of $U$ or the empty
marker $\bot$), $x \in U$ a key and $y \in Y$ a slot, and let $T'$ be the table with $T'(y) = x$
and $T'(z) = T(z)$ for every slot $z \ne y$. Placing $x$ into $y$ in $T$ gives the settled
configuration $[T']$ when $T(y) = \bot$, and the pending configuration $(T', x', y)$ when $T(y)$ is
a key $x'$.

Source: derived here, after [T. Bell and A. Frieze, *O(1) Insertion for Random Walk d-ary Cuckoo
Hashing up to the Load Threshold* (arXiv:2401.14394v4, §1.1, p. 1)][bell2024insertion] and
[S. Walzer, *Insertion Time of Random Walk Cuckoo Hashing below the Peeling Threshold*
(arXiv:2202.05546v2, Figure 1, p. 3)][walzer2022insertion]. -/
def place {U Y : Type*} [DecidableEq Y] (T : Y → Option U) (x : U) (y : Y) :
    Configuration U Y :=
  match T y with
  | none => .settled (Function.update T y (some x))
  | some x' => .pending (Function.update T y (some x)) x' (some y)

/-- **One step of random-walk insertion.** Let $U$ be a type of keys, $Y$ a type of slots with
decidable equality, and $\rho$ a slot rule, assigning a probability mass function
$\rho(T, x, e)$ on $Y$ to every table $T$ (a map giving each slot of $Y$ a key of $U$ or the empty
marker $\bot$), key $x \in U$ and $e \in Y \cup \{\bot\}$. Configurations are pending, written
$(T, x, e)$, or settled, written $[T]$. For a table $T$, a key $x$ and a slot $y$, let
$P(T, x, y)$ be $[T']$ if $T(y) = \bot$ and $(T', x', y)$ if $T(y)$ is a key $x'$, where
$T'(y) = x$ and $T'(z) = T(z)$ for every slot $z \ne y$. The step law from a pending
configuration $(T, x, e)$ is the probability mass function giving each configuration $c$ the
probability under $\rho(T, x, e)$ of the set of slots $y$ with $P(T, x, y) = c$. The step law
from a settled configuration $[T]$ is the point mass at $[T]$.

Source: derived here, after [T. Bell and A. Frieze, *O(1) Insertion for Random Walk d-ary Cuckoo
Hashing up to the Load Threshold* (arXiv:2401.14394v4, §1.1, p. 1)][bell2024insertion] and
[S. Walzer, *Insertion Time of Random Walk Cuckoo Hashing below the Peeling Threshold*
(arXiv:2202.05546v2, Figure 1, p. 3)][walzer2022insertion]. -/
noncomputable def step {U Y : Type*} [DecidableEq Y] (ρ : SlotRule U Y) :
    Configuration U Y → PMF (Configuration U Y)
  | .pending T x e => (ρ T x e).map (place T x)
  | .settled T => PMF.pure (.settled T)

/-- Every set of configurations of random-walk insertion is measurable. -/
instance Configuration.instMeasurableSpace {U Y : Type*} : MeasurableSpace (Configuration U Y) :=
  ⊤

/-- **Transition kernel of random-walk insertion.** Let $U$ be a type of keys, $Y$ a type of
slots with decidable equality, and $\rho$ a slot rule, assigning a probability mass function
$\rho(T, x, e)$ on $Y$ to every table $T$ (a map giving each slot of $Y$ a key of $U$ or the empty
marker $\bot$), key $x \in U$ and $e \in Y \cup \{\bot\}$. Configurations are pending, written
$(T, x, e)$, or settled, written $[T]$, and every set of configurations is measurable. For a
table $T$, a key $x$ and a slot $y$, let $P(T, x, y)$ be $[T']$ if $T(y) = \bot$ and $(T', x', y)$
if $T(y)$ is a key $x'$, where $T'$ agrees with $T$ except that $T'(y) = x$. The transition kernel
sends a pending configuration $(T, x, e)$ to the measure giving each set $S$ of configurations the
probability under $\rho(T, x, e)$ of the set of slots $y$ with $P(T, x, y) \in S$, and sends a
settled configuration $[T]$ to the point mass at $[T]$.

Source: derived here, after [T. Bell and A. Frieze, *O(1) Insertion for Random Walk d-ary Cuckoo
Hashing up to the Load Threshold* (arXiv:2401.14394v4, §1.1, p. 1)][bell2024insertion] and
[S. Walzer, *Insertion Time of Random Walk Cuckoo Hashing below the Peeling Threshold*
(arXiv:2202.05546v2, Figure 1, p. 3)][walzer2022insertion]. -/
noncomputable def transitionKernel {U Y : Type*} [DecidableEq Y] (ρ : SlotRule U Y) :
    Kernel (Configuration U Y) (Configuration U Y) where
  toFun c := (step ρ c).toMeasure
  measurable' := measurable_from_top

/-- The transition kernel of random-walk insertion is a Markov kernel. -/
instance isMarkovKernel_transitionKernel {U Y : Type*} [DecidableEq Y] (ρ : SlotRule U Y) :
    IsMarkovKernel (transitionKernel ρ) :=
  ⟨fun c => PMF.toMeasure.isProbabilityMeasure (step ρ c)⟩

/-- **Random-walk insertion driven by a slot rule.** Let $U$ be a type of keys, $Y$ a type of
slots with decidable equality, and $\rho$ a slot rule, assigning a probability mass function
$\rho(T, x, e)$ on $Y$ to every table $T$ (a map giving each slot of $Y$ a key of $U$ or the empty
marker $\bot$), key $x \in U$ and $e \in Y \cup \{\bot\}$. Let $T$ be a table and $x_1 \in U$ a
key. Configurations are pending, written $(T, x, e)$, or settled, written $[T]$. Random-walk
insertion of $x_1$ into $T$ driven by $\rho$ is the law of the Markov chain
$C_0, C_1, C_2, \dots$ of configurations with $C_0 = (T, x_1, \bot)$ in which, given
$C_0, \dots, C_t$, the configuration $C_{t+1}$ is obtained as follows. If $C_t$ is the pending
configuration $(T_t, x, e)$, a slot $y$ is drawn with law $\rho(T_t, x, e)$, the table $T_{t+1}$
agrees with $T_t$ except that $T_{t+1}(y) = x$, and $C_{t+1}$ is $[T_{t+1}]$ if $T_t(y) = \bot$ and
$(T_{t+1}, x', y)$ if $T_t(y)$ is a key $x'$. If $C_t$ is settled, then $C_{t+1} = C_t$. The law is
a measure on sequences of configurations, for the product of the σ-algebras in which every set of
configurations is measurable.

Source: derived here, after [T. Bell and A. Frieze, *O(1) Insertion for Random Walk d-ary Cuckoo
Hashing up to the Load Threshold* (arXiv:2401.14394v4, §1.1, p. 1)][bell2024insertion] and
[S. Walzer, *Insertion Time of Random Walk Cuckoo Hashing below the Peeling Threshold*
(arXiv:2202.05546v2, §1, p. 2, and Figure 1, p. 3)][walzer2022insertion]. -/
noncomputable def walk {U Y : Type*} [DecidableEq Y] (ρ : SlotRule U Y) (T : Y → Option U)
    (x₁ : U) : Measure (ℕ → Configuration U Y) :=
  markovChainMeasure (transitionKernel ρ) (Measure.dirac (.pending T x₁ none))

/-- **Insertion time.** Let $U$ be a type of keys and $Y$ a type of slots. Configurations are
pending, written $(T, x, e)$, or settled, written $[T]$, where $T$ is a table (a map giving each
slot of $Y$ a key of $U$ or the empty marker $\bot$), $x \in U$ and $e \in Y \cup \{\bot\}$. The
insertion time of a sequence $C_0, C_1, C_2, \dots$ of configurations is the least
$t \in \mathbb{N}$ such that $C_t$ is settled, and it is $\infty$ when no $C_t$ is settled.

Source: derived here, after [S. Walzer, *Insertion Time of Random Walk Cuckoo Hashing below the
Peeling Threshold* (arXiv:2202.05546v2, Figure 1, p. 3)][walzer2022insertion]. -/
noncomputable def insertionTime {U Y : Type*} (ω : ℕ → Configuration U Y) : ℕ∞ :=
  hittingAfter (fun t (ω' : ℕ → Configuration U Y) => ω' t) (Set.range Configuration.settled) 0 ω

/-- **Slot rule of the uniform walk.** Let $U$ be a type of keys, $Y$ a type of slots, $d$ a
positive integer and $h_i \colon U \to Y$ for $i$ in a set $[d]$ of $d$ indices. This slot rule
$\rho$ assigns to every table $T$ (a map giving each slot of $Y$ a key of $U$ or the empty marker
$\bot$), key $x \in U$ and $e \in Y \cup \{\bot\}$ the law of $h_i(x)$ for an index $i$ drawn
uniformly from $[d]$:

$$\rho(T, x, e)(y) = \frac{|\{i \in [d] : h_i(x) = y\}|}{d} \qquad (y \in Y).$$

Source: [T. Bell and A. Frieze, *O(1) Insertion for Random Walk d-ary Cuckoo Hashing up to the
Load Threshold* (arXiv:2401.14394v4, §1.1, p. 1)][bell2024insertion]. -/
noncomputable def uniformRule {U Y : Type*} {d : ℕ} [NeZero d] (h : Fin d → U → Y) :
    SlotRule U Y :=
  fun _ x _ => (uniformOfFintype (Fin d)).map fun i => h i x

/-- **Slot rule of the walk without immediate return.** Let $U$ be a type of keys, $Y$ a type of
slots with decidable equality, $d$ a positive integer and $h_i \colon U \to Y$ for $i$ in a set
$[d]$ of $d$ indices. Write $\rho$ for this slot rule, and let $T$ be a table (a map giving each
slot of $Y$ a key of $U$ or the empty marker $\bot$) and $x \in U$ a key. At $e = \bot$ the rule
gives the law of $h_i(x)$ for $i$ uniform on $[d]$:

$$\rho(T, x, \bot)(y) = \frac{|\{i \in [d] : h_i(x) = y\}|}{d} \qquad (y \in Y).$$

At a slot $e \in Y$, let $I = \{i \in [d] : h_i(x) \ne e\}$. If $I$ is nonempty, the rule gives the
law of $h_i(x)$ for $i$ uniform on $I$:

$$\rho(T, x, e)(y) = \frac{|\{i \in I : h_i(x) = y\}|}{|I|} \qquad (y \in Y);$$

if $I$ is empty, that is, if $h_i(x) = e$ for every $i \in [d]$, it gives the point mass at $e$.
When $e = h_j(x)$ for exactly one index $j$, the set $I$ is $[d] \setminus \{j\}$, which has
$d - 1$ elements; when $e = h_j(x)$ for several indices $j$, all of them are left out of $I$; and
when $e \ne h_j(x)$ for every $j$, the set $I$ is all of $[d]$.

Source: derived here, after [S. Walzer, *Insertion Time of Random Walk Cuckoo Hashing below the
Peeling Threshold* (arXiv:2202.05546v2, §1, p. 2, and Figure 1, p. 3)][walzer2022insertion],
whose walk lets an evicted key choose among its other candidate slots. The treatment of a key
whose candidate slots repeat is derived here. -/
noncomputable def noImmediateReturnRule {U Y : Type*} {d : ℕ} [NeZero d] [DecidableEq Y]
    (h : Fin d → U → Y) : SlotRule U Y
  | _, x, none => (uniformOfFintype (Fin d)).map fun i => h i x
  | _, x, some e =>
      if hI : (Finset.univ.filter fun i => h i x ≠ e).Nonempty then
        (uniformOfFinset _ hI).map fun i => h i x
      else PMF.pure e

/-- **Free-slot-first slot rule.** Let $U$ be a type of keys, $Y$ a type of slots, $d$ a positive
integer, $h_i \colon U \to Y$ for $i$ in a set $[d]$ of $d$ indices, and $\rho$ a slot rule,
assigning a probability mass function $\rho(T, x, e)$ on $Y$ to every table $T$ (a map giving each
slot of $Y$ a key of $U$ or the empty marker $\bot$), key $x \in U$ and $e \in Y \cup \{\bot\}$.
The rule $\rho$ is free-slot-first for these functions when, for every table $T$, key $x$ and
$e$, the following two conditions hold.

1. If $T(h_i(x)) = \bot$ for some $i \in [d]$, then every slot $y$ with $\rho(T, x, e)(y) > 0$
   satisfies $y = h_j(x)$ for some $j \in [d]$ and $T(y) = \bot$.
2. If $T(h_i(x)) \ne \bot$ for every $i \in [d]$, then $\rho(T, x, e)$ is the law of $h_i(x)$ for
   $i$ uniform on $[d]$: $\rho(T, x, e)(y) = |\{i \in [d] : h_i(x) = y\}| / d$ for every $y \in Y$.

The condition does not fix which free candidate slot is chosen when there are several.

Source: derived here, after [S. Walzer, *Insertion Time of Random Walk Cuckoo Hashing below the
Peeling Threshold* (arXiv:2202.05546v2, §1, p. 4)][walzer2022insertion]. -/
def IsFreeSlotFirst {U Y : Type*} {d : ℕ} [NeZero d] (h : Fin d → U → Y) (ρ : SlotRule U Y) :
    Prop :=
  ∀ (T : Y → Option U) (x : U) (e : Option Y),
    ((∃ i, T (h i x) = none) →
      ∀ y ∈ (ρ T x e).support, (∃ j, h j x = y) ∧ T y = none) ∧
    ((∀ i, T (h i x) ≠ none) → ρ T x e = (uniformOfFintype (Fin d)).map fun i => h i x)

/-- **New key for a d-ary cuckoo hash table.** Let $U$ be a type of keys, $Y$ a type of slots, $d$
a natural number, $h_i \colon U \to Y$ for $i$ in a set $[d]$ of $d$ indices, $X \subseteq U$ a
finite set of keys, $a \colon X \to Y$ a map, $T$ a table (a map giving each slot of $Y$ a key of
$U$ or the empty marker $\bot$) and $x_1 \in U$ a key. The key $x_1$ is new for the table $T$
storing $X$ at $a$ when the following three conditions hold: $a$ is injective and, for every
$x \in X$, $a(x) = h_i(x)$ for some $i \in [d]$; for every slot $y$ and key $k$, $T(y) = k$
exactly when $k \in X$ and $a(k) = y$; and $x_1 \notin X$.

Source: derived here, after [T. Bell and A. Frieze, *O(1) Insertion for Random Walk d-ary Cuckoo
Hashing up to the Load Threshold* (arXiv:2401.14394v4, §1.1, p. 1)][bell2024insertion]. -/
def IsNewKey {U Y : Type*} {d : ℕ} (h : Fin d → U → Y) (X : Finset U) (a : ↥X → Y)
    (T : Y → Option U) (x₁ : U) : Prop :=
  IsAssignment X h a ∧ Represents X a T ∧ x₁ ∉ X

end Cslib.Algorithms.Lean.RandomWalkCuckooInsertion
