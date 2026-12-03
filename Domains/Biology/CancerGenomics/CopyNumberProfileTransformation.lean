/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# Copy-number profile transformation under multi-copy amplifications and deletions

A copy-number profile (CNP) of dimension `n` is a vector `u ∈ ℕⁿ`. An event `(s, t, δ)` with
`s ≤ t` and `δ ≠ 0` changes every affected position `i ∈ [s, t]` with `u i > 0` to
`max (u i + δ) 0` and leaves the other positions alone, so a null position (copy number `0`) is
never regained. A cost function `f : ℕ × ℤ → ℕ∞` prices an event by the maximum of `f (u i, δ)`
over its interval, a sequence of events by the sum of its event costs, and `distance f u v` is the
least cost of a sequence turning `u` into `v` (`⊤` when there is none).

The module proves the general facts of Cordonnier and Lafond:

* zero absorption (`applySeq_eq_zero`) and additivity in the absence of null positions
  (`applySeq_eq_add_netChange`);
* monotonicity under deleting a position (`distance_removeNth_le`, Proposition 1);
* amp-first reordering (`applySeq_eq_of_isAmpFirstReordering`, Proposition 2);
* the staircase lower bound (`le_distance_of_isStaircase`, Lemma 1).

It also defines the bounded CNP-transformation decision problem (`boundedTransformationDec`), the
language in which the source's strong NP-hardness theorem is stated.

Positions are indexed by `Fin n`, i.e. `0, …, n - 1`; the source numbers them `1, …, n`.

## References

* G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy amplifications
  and deletions", *BMC Genomics* 21 (Suppl 2) (2020), 198,
  <https://doi.org/10.1186/s12864-020-6611-3> (open access: PMC7160889), sections "Preliminary
  notions", "Minimum cost transformations", "General properties" and "Strong NP-hardness".
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.CopyNumberProfileTransformation

variable {n : ℕ}

/-- **Copy-number profiles.** A copy-number profile (CNP) of dimension $n$ is a vector
$u = (u_0, \dots, u_{n-1}) \in \mathbb{N}^n$ of non-negative integers, where $u_i$ is the copy
number of position $i$ of a reference chromosome cut into $n$ contiguous positions. Positions are
indexed by `Fin n`, that is $0, \dots, n-1$; the source numbers them $1, \dots, n$.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Preliminary
notions", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
abbrev Profile (n : ℕ) : Type := Fin n → ℕ

/-- **Profiles without null positions.** A position $i$ of a copy-number profile $u$ is null when
$u_i = 0$. The profile $u$ has no null position when $u_i > 0$ for every position $i$.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Preliminary
notions", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
def NoNullPosition (u : Profile n) : Prop :=
  ∀ i, 0 < u i

/-- **Difference vector.** The difference vector of two copy-number profiles $u$ and $v$ of the
same dimension $n$ is the integer vector $w = u - v$ with $w_i = u_i - v_i \in \mathbb{Z}$ for
every position $i$.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Preliminary
notions", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
def difference (u v : Profile n) : Fin n → ℤ :=
  fun i => (u i : ℤ) - v i

/-- **Events.** An event on copy-number profiles of dimension $n$ is a triple $e = (s, t, \delta)$
of positions $s \le t$ and an integer $\delta \ne 0$: the positions $s, \dots, t$ are affected and
$\delta$ is the amount of change. The event is an amplification when $\delta > 0$ and a deletion
when $\delta < 0$.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Preliminary
notions", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
structure Event (n : ℕ) where
  /-- The first affected position $s$. -/
  s : Fin n
  /-- The last affected position $t$. -/
  t : Fin n
  /-- The amount of change $\delta$. -/
  δ : ℤ
  /-- The affected interval is nonempty: $s \le t$. -/
  s_le_t : s ≤ t
  /-- The amount of change is nonzero. -/
  δ_ne_zero : δ ≠ 0
  deriving DecidableEq

namespace Event

/-- **Positions affected by an event.** The event $e = (s, t, \delta)$ affects the position $i$
when $s \le i \le t$.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Preliminary
notions", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
def Affects (e : Event n) (i : Fin n) : Prop :=
  e.s ≤ i ∧ i ≤ e.t

instance (e : Event n) (i : Fin n) : Decidable (e.Affects i) :=
  inferInstanceAs (Decidable (e.s ≤ i ∧ i ≤ e.t))

/-- **Applying an event.** Applying the event $e = (s, t, \delta)$ to a copy-number profile $u$
gives the profile $u\langle e\rangle$ with $u\langle e\rangle_i = \max(u_i + \delta, 0)$ when
$s \le i \le t$ and $u_i > 0$, and $u\langle e\rangle_i = u_i$ otherwise. A copy number never
drops below $0$, and a null position stays null: amplification never raises a copy number $0$.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Preliminary
notions", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
def apply (e : Event n) (u : Profile n) : Profile n :=
  fun i => if e.Affects i ∧ 0 < u i then ((u i : ℤ) + e.δ).toNat else u i

end Event

/-- **Applying a sequence of events.** For a finite sequence of events $E = (e_1, \dots, e_k)$
and a copy-number profile $u$, the profile
$u\langle E\rangle = u\langle e_1\rangle\langle e_2\rangle\cdots\langle e_k\rangle$ is obtained by
applying the events one after the other, in order; the empty sequence leaves $u$ unchanged. The
sequence $E$ transforms $u$ into $v$ when $u\langle E\rangle = v$.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Preliminary
notions", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
def applySeq : Profile n → List (Event n) → Profile n
  | u, [] => u
  | u, e :: E => applySeq (e.apply u) E

/-- **Cost functions.** A cost function is a map $f : \mathbb{N} \times \mathbb{Z} \to
\mathbb{N} \cup \{\infty\}$: $f(c, \delta)$ is the cost of altering a copy number $c$ by the
amount $\delta$, and the value $\infty$ (written $\top$) forbids that alteration. The source takes
the values of $f$ positive (`IsPositive`); the definitions below do not assume it.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Minimum cost
transformations", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
abbrev CostFunction : Type := ℕ × ℤ → ℕ∞

/-- **Positive cost functions.** A cost function $f$ is positive when $f(c, \delta) > 0$ for every
copy number $c \in \mathbb{N}$ and every $\delta \in \mathbb{Z}$; the value $\infty$ counts as
positive.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Minimum cost
transformations", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
def IsPositive (f : CostFunction) : Prop :=
  ∀ c δ, 0 < f (c, δ)

/-- **Cost of an event.** The cost of applying the event $e = (s, t, \delta)$ to a copy-number
profile $u$ under the cost function $f$ is the maximum cost over the affected positions,
$\mathrm{cost}_f(u, e) = \max_{s \le i \le t} f(u_i, \delta)$. The maximum ranges over the
nonempty interval $[s, t]$, null positions included.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Minimum cost
transformations", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
noncomputable def eventCost (f : CostFunction) (u : Profile n) (e : Event n) : ℕ∞ :=
  (Finset.Icc e.s e.t).sup fun i => f (u i, e.δ)

/-- **Cost of a sequence of events.** The cost of a sequence of events $E = (e_1, \dots, e_k)$
applied to a copy-number profile $u$ under the cost function $f$ is the sum of the costs of the
successive events,
$\mathrm{cost}_f(u, E) = \sum_{j=1}^{k} \mathrm{cost}_f(u\langle e_1, \dots, e_{j-1}\rangle,
e_j)$; the empty sequence costs $0$.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Minimum cost
transformations", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
noncomputable def seqCost (f : CostFunction) : Profile n → List (Event n) → ℕ∞
  | _, [] => 0
  | u, e :: E => eventCost f u e + seqCost f (e.apply u) E

/-- **Transformation distance.** The $f$-distance from a copy-number profile $u$ to a profile $v$
of the same dimension is the least cost of a sequence of events transforming $u$ into $v$,
$d_f(u, v) = \inf \{\mathrm{cost}_f(u, E) : u\langle E\rangle = v\}$. When no sequence
transforms $u$ into $v$ (the source leaves $d_f(u, v)$ undefined then) the infimum is
$\infty$; otherwise it is attained by an optimal sequence (`exists_seqCost_eq_distance`). The
distance need not be symmetric.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Minimum cost
transformations", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
noncomputable def distance (f : CostFunction) (u v : Profile n) : ℕ∞ :=
  ⨅ (E : List (Event n)) (_ : applySeq u E = v), seqCost f u E

/-- **Unit-cost functions.** A cost function $f$ is unit-cost when $f(c, \delta) \in \{1, \infty\}$
for every copy number $c$ and every $\delta \in \mathbb{Z}$: every event is either allowed at cost
$1$ or forbidden.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Minimum cost
transformations", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
def IsUnitCost (f : CostFunction) : Prop :=
  ∀ c δ, f (c, δ) = 1 ∨ f (c, δ) = ⊤

/-- **Deletion-permissive cost functions.** A cost function $f$ is deletion-permissive when
$f(c, \delta) = 1$ for every copy number $c$ and every $\delta < 0$: deletions of any amount
cost $1$.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Minimum cost
transformations", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
def IsDeletionPermissive (f : CostFunction) : Prop :=
  ∀ c δ, δ < 0 → f (c, δ) = 1

/-- **The MEDICC cost function.** The cost function $\mathrm{mdc}$ allows only changes by one copy:
$\mathrm{mdc}(c, \delta) = 1$ when $\delta \in \{1, -1\}$, and $\mathrm{mdc}(c, \delta) = \infty$
otherwise.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Minimum cost
transformations", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
def mdc : CostFunction :=
  fun x => if x.2 = 1 ∨ x.2 = -1 then 1 else ⊤

/-- **The doubling cost function.** The cost function $\mathrm{dbl}$ allows a copy number at most to
double in one event: $\mathrm{dbl}(c, \delta) = 1$ when $c + \delta \le 2c$, and
$\mathrm{dbl}(c, \delta) = \infty$ otherwise. Every deletion is allowed.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Minimum cost
transformations", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
def dbl : CostFunction :=
  fun x => if (x.1 : ℤ) + x.2 ≤ 2 * x.1 then 1 else ⊤

/-- **The unconstrained cost function.** The cost function $\mathrm{any}$ allows every change at
cost $1$: $\mathrm{any}(c, \delta) = 1$ for every $c$ and $\delta$.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Minimum cost
transformations", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
def any : CostFunction :=
  fun _ => 1

/-- **The deletions-only cost function.** The cost function that allows only deletions, each at
cost $1$: its value at $(c, \delta)$ is $1$ when $\delta < 0$ and $\infty$ otherwise. It is
unit-cost and deletion-permissive.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Strong
NP-hardness" (the case where only deletions are allowed),
https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
def onlyDeletions : CostFunction :=
  fun x => if x.2 < 0 then 1 else ⊤

/-- **Amp-first sequences.** A sequence of events is amp-first when all its amplifications come
before all its deletions: it is a sequence $A$ followed by a sequence $D$, where every event of
$A$ has $\delta > 0$ and every event of $D$ has $\delta < 0$.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "General
properties", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
def IsAmpFirst (E : List (Event n)) : Prop :=
  ∃ A D : List (Event n), E = A ++ D ∧ (∀ e ∈ A, 0 < e.δ) ∧ ∀ e ∈ D, e.δ < 0

/-- **Amp-first reorderings.** A sequence $E'$ is an amp-first reordering of a sequence $E$ when
$E'$ is amp-first and contains the same events as $E$, with the same multiplicities: $E'$ is a
permutation of $E$.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "General
properties", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
def IsAmpFirstReordering (E E' : List (Event n)) : Prop :=
  E'.Perm E ∧ IsAmpFirst E'

/-- **Staircases.** For an integer vector $w$ of dimension $n$ and positions $a, b$, the interval
$[a, b]$ is a staircase of $w$ when $a \le b$ and $0 < w_a < w_{a+1} < \dots < w_b$. Its length
is $b - a + 1$.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "General
properties", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
def IsStaircase (w : Fin n → ℤ) (a b : Fin n) : Prop :=
  a ≤ b ∧ 0 < w a ∧ StrictMonoOn w (Set.Icc a b)

/-- **Net change at a position.** The net change of a sequence of events $E$ at a position $i$ is
the sum of the amounts $\delta$ of the events of $E$ that affect $i$, counted with multiplicity:
$\sum_{e \in E,\ s_e \le i \le t_e} \delta_e \in \mathbb{Z}$.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, proof of Proposition 2,
https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
def netChange (E : List (Event n)) (i : Fin n) : ℤ :=
  (E.map fun e => if e.Affects i then e.δ else 0).sum

/-- **Profile of a list.** For a dimension $n$ and a finite list $l = (l_0, l_1, \dots)$ of natural
numbers, the copy-number profile of dimension $n$ whose entry at position $i$ is $l_i$, and $0$
for the positions $i$ past the end of $l$. -/
def toProfile (n : ℕ) (l : List ℕ) : Profile n :=
  fun i => l.getD i 0

/-- **Bounded instances without null positions.** For a polynomial $p$ with natural-number
coefficients, a triple $(u, v, k)$ of two finite lists of natural numbers and a natural number is
a $p$-bounded instance without null positions when $u$ and $v$ have the same length $n$ and every
entry $c$ of $u$ and of $v$ satisfies $1 \le c \le p(n)$: the copy numbers are positive and
polynomially bounded in the number of positions. The bound $k$ is unrestricted.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Background",
paragraph "Our results" (strong hardness holds even if the maximum value in $u$ and $v$ is
polynomial in $n$) and Theorem 1, https://doi.org/10.1186/s12864-020-6611-3 (open access:
PMC7160889). -/
def IsBoundedInstance (p : Polynomial ℕ) (x : List ℕ × List ℕ × ℕ) : Prop :=
  x.1.length = x.2.1.length ∧ ∀ c ∈ x.1 ++ x.2.1, 0 < c ∧ c ≤ p.eval x.1.length

open Classical in
/-- **Bounded CNP-transformation problem.** For a cost function $f$ and a polynomial $p$ with
natural-number coefficients, the decision problem that accepts a bitstring $x$ exactly when $x$
decodes, under the canonical bitstring encoding (natural numbers in binary), to a triple
$(u, v, k)$ that is a $p$-bounded instance without null positions (`IsBoundedInstance`) and such
that $d_f(u, v) \le k$, where $u$ and $v$ are read as copy-number profiles of dimension
$n = |u|$. Bitstrings that do not decode to such a triple are rejected. It is the
CNP-transformation problem (given $u$, $v$ and $k$, is $d_f(u, v) \le k$?) restricted to
instances without null positions whose copy numbers are at most $p(n)$.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Minimum cost
transformations" (the CNP-transformation problem) and Theorem 1,
https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
noncomputable def boundedTransformationDec (f : CostFunction) (p : Polynomial ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := List ℕ × List ℕ × ℕ) x with
  | some (u, v, k) =>
      decide (IsBoundedInstance p (u, v, k) ∧
        distance f (toProfile u.length u) (toProfile u.length v) ≤ k)
  | none => false

/-! ### Basic facts -/

@[simp]
theorem applySeq_nil (u : Profile n) : applySeq u [] = u :=
  rfl

@[simp]
theorem applySeq_cons (u : Profile n) (e : Event n) (E : List (Event n)) :
    applySeq u (e :: E) = applySeq (e.apply u) E :=
  rfl

theorem applySeq_append (u : Profile n) (E F : List (Event n)) :
    applySeq u (E ++ F) = applySeq (applySeq u E) F := by
  induction E generalizing u with
  | nil => rfl
  | cons e E ih => exact ih _

@[simp]
theorem seqCost_nil (f : CostFunction) (u : Profile n) : seqCost f u [] = 0 :=
  rfl

@[simp]
theorem seqCost_cons (f : CostFunction) (u : Profile n) (e : Event n) (E : List (Event n)) :
    seqCost f u (e :: E) = eventCost f u e + seqCost f (e.apply u) E :=
  rfl

theorem Event.apply_eq_zero {e : Event n} {u : Profile n} {i : Fin n} (h : u i = 0) :
    e.apply u i = 0 := by
  simp [Event.apply, h]

/-- **Zero absorption.** If the position $i$ of a copy-number profile $u$ is null, $u_i = 0$, then
it stays null under every sequence of events $E$: $u\langle E\rangle_i = 0$. A lost position is
never regained.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Preliminary
notions", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
theorem applySeq_eq_zero {u : Profile n} {i : Fin n} (h : u i = 0) (E : List (Event n)) :
    applySeq u E i = 0 := by
  induction E generalizing u with
  | nil => exact h
  | cons e E ih => exact ih (Event.apply_eq_zero h)

theorem NoNullPosition.of_applySeq {u : Profile n} {E : List (Event n)}
    (h : NoNullPosition (applySeq u E)) : NoNullPosition u :=
  fun i => Nat.pos_of_ne_zero fun h0 => (h i).ne' (applySeq_eq_zero h0 E)

@[simp]
theorem netChange_nil (i : Fin n) : netChange [] i = 0 :=
  rfl

theorem netChange_cons (e : Event n) (E : List (Event n)) (i : Fin n) :
    netChange (e :: E) i = (if e.Affects i then e.δ else 0) + netChange E i := by
  simp [netChange]

theorem netChange_append (E F : List (Event n)) (i : Fin n) :
    netChange (E ++ F) i = netChange E i + netChange F i := by
  simp [netChange]

theorem netChange_perm {E F : List (Event n)} (h : E.Perm F) (i : Fin n) :
    netChange E i = netChange F i :=
  (h.map _).sum_eq

/-- **Additivity without null positions.** If the profile $u\langle E\rangle$ obtained from a
copy-number profile $u$ by a sequence of events $E$ has no null position, then no copy number was
truncated at $0$ along the way, and for every position $i$,
$u\langle E\rangle_i = u_i + \sum_{e \in E,\ s_e \le i \le t_e} \delta_e$ in $\mathbb{Z}$.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, proof of Proposition 2,
https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
theorem applySeq_eq_add_netChange {u : Profile n} {E : List (Event n)}
    (h : NoNullPosition (applySeq u E)) (i : Fin n) :
    (applySeq u E i : ℤ) = u i + netChange E i := by
  induction E generalizing u with
  | nil => simp
  | cons e E ih =>
    rw [applySeq_cons] at h ⊢
    rw [ih h, netChange_cons]
    have hpos : 0 < e.apply u i := NoNullPosition.of_applySeq h i
    have hu : 0 < u i := Nat.pos_of_ne_zero fun h0 => hpos.ne' (Event.apply_eq_zero h0)
    by_cases ha : e.Affects i
    · have h1 : e.apply u i = ((u i : ℤ) + e.δ).toNat := by simp [Event.apply, ha, hu]
      rw [h1] at hpos ⊢
      simp only [ha, ↓reduceIte]
      omega
    · have h1 : e.apply u i = u i := by simp [Event.apply, ha]
      rw [h1]
      simp [ha]

private theorem applySeq_eq_add_netChange_of_take {u : Profile n} {E : List (Event n)}
    (h : ∀ k (i : Fin n), 0 < (u i : ℤ) + netChange (E.take k) i) (i : Fin n) :
    (applySeq u E i : ℤ) = u i + netChange E i := by
  induction E generalizing u with
  | nil => simp
  | cons e E ih =>
    have step : ∀ j, ((e.apply u j : ℕ) : ℤ) = u j + (if e.Affects j then e.δ else 0) := by
      intro j
      have h0 := h 0 j
      have h1 := h 1 j
      simp only [List.take_zero, netChange_nil, add_zero] at h0
      simp only [List.take_succ_cons, List.take_zero, netChange_cons, netChange_nil,
        add_zero] at h1
      have hu : 0 < u j := by exact_mod_cast h0
      by_cases ha : e.Affects j
      · simp only [ha, ↓reduceIte] at h1 ⊢
        simp only [Event.apply, ha, hu, and_self, ↓reduceIte]
        omega
      · simp [Event.apply, ha]
    have hE : ∀ k (j : Fin n), 0 < ((e.apply u j : ℕ) : ℤ) + netChange (E.take k) j := by
      intro k j
      have := h (k + 1) j
      rw [List.take_succ_cons, netChange_cons] at this
      rw [step j]
      omega
    rw [applySeq_cons, ih hE, step i, netChange_cons]
    omega

private theorem netChange_nonneg {L : List (Event n)} (hL : ∀ e ∈ L, 0 < e.δ) (i : Fin n) :
    0 ≤ netChange L i := by
  induction L with
  | nil => simp
  | cons e L ih =>
    rw [netChange_cons]
    have h1 := hL e (by simp)
    have h2 := ih fun e' he' => hL e' (by simp [he'])
    split_ifs <;> omega

private theorem netChange_nonpos {L : List (Event n)} (hL : ∀ e ∈ L, e.δ < 0) (i : Fin n) :
    netChange L i ≤ 0 := by
  induction L with
  | nil => simp
  | cons e L ih =>
    rw [netChange_cons]
    have h1 := hL e (by simp)
    have h2 := ih fun e' he' => hL e' (by simp [he'])
    split_ifs <;> omega

private theorem netChange_le_take {L : List (Event n)} (hL : ∀ e ∈ L, e.δ < 0) (m : ℕ)
    (i : Fin n) : netChange L i ≤ netChange (L.take m) i := by
  have h := netChange_nonpos (L := L.drop m) (fun e he => hL e (List.mem_of_mem_drop he)) i
  have h2 := netChange_append (L.take m) (L.drop m) i
  rw [List.take_append_drop] at h2
  omega

/-- **Amp-first reordering** (Cordonnier and Lafond, Proposition 2). Let $u$ and $v$ be
copy-number profiles of the same dimension, $v$ without null positions, and let the sequence of
events $E$ transform $u$ into $v$, $u\langle E\rangle = v$. Then every amp-first reordering $E'$
of $E$ (a permutation of $E$ in which all amplifications precede all deletions) also transforms
$u$ into $v$: $u\langle E'\rangle = v$. The source also assumes that $u$ has no null position,
which follows from the other hypotheses (`applySeq_eq_zero`).

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, Proposition 2,
https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
theorem applySeq_eq_of_isAmpFirstReordering {u v : Profile n} {E E' : List (Event n)}
    (hv : NoNullPosition v) (hE : applySeq u E = v) (hE' : IsAmpFirstReordering E E') :
    applySeq u E' = v := by
  obtain ⟨hperm, A, D, rfl, hA, hD⟩ := hE'
  subst hE
  have hu : NoNullPosition u := NoNullPosition.of_applySeq hv
  have key : ∀ k (j : Fin n), 0 < (u j : ℤ) + netChange ((A ++ D).take k) j := by
    intro k j
    rw [List.take_append, netChange_append]
    have huj : (0 : ℤ) < u j := by exact_mod_cast hu j
    by_cases hk : k ≤ A.length
    · have h0 : k - A.length = 0 := by omega
      rw [h0, List.take_zero, netChange_nil, add_zero]
      have := netChange_nonneg (L := A.take k) (fun e he => hA e (List.mem_of_mem_take he)) j
      omega
    · rw [List.take_of_length_le (by omega)]
      have h1 := netChange_le_take hD (k - A.length) j
      have h2 := applySeq_eq_add_netChange hv j
      rw [← netChange_perm hperm j, netChange_append] at h2
      have h3 : (0 : ℤ) < applySeq u E j := by exact_mod_cast hv j
      omega
  funext i
  have h1 := applySeq_eq_add_netChange_of_take key i
  have h2 := applySeq_eq_add_netChange hv i
  rw [netChange_perm hperm i] at h1
  exact_mod_cast h1.trans h2.symm

/-! ### Monotonicity under deleting a position -/

private theorem val_succAbove (p : Fin (n + 1)) (j : Fin n) :
    ((p.succAbove j : Fin (n + 1)) : ℕ) = if (j : ℕ) < p then (j : ℕ) else j + 1 := by
  rcases lt_or_ge (j : ℕ) p with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]
    simp [h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]
    simp [Nat.not_lt.2 h]

/-- The event `e` with the position `p` deleted: `none` when `e` affects only `p`. -/
private def restrictEvent (p : Fin (n + 1)) (e : Event (n + 1)) : Option (Event n) :=
  if h : (e.s : ℕ) = p ∧ (e.t : ℕ) = p then none
  else
    some
      { s := ⟨if (e.s : ℕ) ≤ p then e.s else e.s - 1, by
          have h1 := e.s.isLt; have h2 := e.t.isLt; have h3 := p.isLt
          have h4 : (e.s : ℕ) ≤ e.t := e.s_le_t
          split_ifs <;> omega⟩
        t := ⟨if (e.t : ℕ) < p then e.t else e.t - 1, by
          have h1 := e.s.isLt; have h2 := e.t.isLt; have h3 := p.isLt
          have h4 : (e.s : ℕ) ≤ e.t := e.s_le_t
          split_ifs <;> omega⟩
        δ := e.δ
        s_le_t := by
          have h4 : (e.s : ℕ) ≤ e.t := e.s_le_t
          rw [Fin.mk_le_mk]
          split_ifs <;> omega
        δ_ne_zero := e.δ_ne_zero }

private theorem restrictEvent_spec {p : Fin (n + 1)} {e : Event (n + 1)} {e' : Event n}
    (h : restrictEvent p e = some e') :
    e'.δ = e.δ ∧ ∀ j : Fin n, e'.Affects j ↔ e.Affects (p.succAbove j) := by
  unfold restrictEvent at h
  by_cases hst : (e.s : ℕ) = p ∧ (e.t : ℕ) = p
  · simp only [hst, and_self, ↓reduceDIte, reduceCtorEq] at h
  simp only [hst, ↓reduceDIte, Option.some.injEq] at h
  subst h
  refine ⟨rfl, fun j => ?_⟩
  have h4 : (e.s : ℕ) ≤ e.t := e.s_le_t
  simp only [Event.Affects, Fin.le_def, val_succAbove]
  split_ifs <;> omega

private theorem not_affects_of_restrictEvent_eq_none {p : Fin (n + 1)} {e : Event (n + 1)}
    (h : restrictEvent p e = none) (j : Fin n) : ¬ e.Affects (p.succAbove j) := by
  unfold restrictEvent at h
  by_cases hst : (e.s : ℕ) = p ∧ (e.t : ℕ) = p
  swap
  · simp only [hst, ↓reduceDIte, reduceCtorEq] at h
  simp only [Event.Affects, Fin.le_def, val_succAbove]
  split_ifs <;> omega

private def applyOpt : Option (Event n) → Profile n → Profile n
  | none, u => u
  | some e, u => e.apply u

private theorem removeNth_apply (p : Fin (n + 1)) (e : Event (n + 1)) (u : Profile (n + 1)) :
    (Fin.removeNth p (e.apply u) : Profile n) =
      applyOpt (restrictEvent p e) (Fin.removeNth p u) := by
  funext j
  rcases h : restrictEvent p e with _ | e'
  · simp [applyOpt, Fin.removeNth_apply, Event.apply, not_affects_of_restrictEvent_eq_none h j]
  · obtain ⟨hδ, haff⟩ := restrictEvent_spec h
    simp [applyOpt, Fin.removeNth_apply, Event.apply, haff j, hδ]

private def restrictSeq (p : Fin (n + 1)) (E : List (Event (n + 1))) : List (Event n) :=
  E.filterMap (restrictEvent p)

private theorem applySeq_restrictSeq (p : Fin (n + 1)) (u : Profile (n + 1))
    (E : List (Event (n + 1))) :
    applySeq (Fin.removeNth p u) (restrictSeq p E) = Fin.removeNth p (applySeq u E) := by
  induction E generalizing u with
  | nil => rfl
  | cons e E ih =>
    have h := removeNth_apply p e u
    rcases hr : restrictEvent p e with _ | e'
    · rw [hr] at h
      simp only [applyOpt] at h
      simp only [restrictSeq, List.filterMap_cons, hr, applySeq_cons] at ih ⊢
      rw [← h, ih]
    · rw [hr] at h
      simp only [applyOpt] at h
      simp only [restrictSeq, List.filterMap_cons, hr, applySeq_cons] at ih ⊢
      rw [← h, ih]

private theorem eventCost_restrictEvent_le {p : Fin (n + 1)} {e : Event (n + 1)} {e' : Event n}
    (h : restrictEvent p e = some e') (f : CostFunction) (u : Profile (n + 1)) :
    eventCost f (Fin.removeNth p u) e' ≤ eventCost f u e := by
  obtain ⟨hδ, haff⟩ := restrictEvent_spec h
  unfold eventCost
  refine Finset.sup_le fun j hj => ?_
  have hj' : e.Affects (p.succAbove j) := (haff j).1 (Finset.mem_Icc.1 hj)
  rw [hδ]
  exact Finset.le_sup (f := fun i => f (u i, e.δ)) (Finset.mem_Icc.2 hj')

private theorem seqCost_restrictSeq_le (f : CostFunction) (p : Fin (n + 1))
    (u : Profile (n + 1)) (E : List (Event (n + 1))) :
    seqCost f (Fin.removeNth p u) (restrictSeq p E) ≤ seqCost f u E := by
  induction E generalizing u with
  | nil => simp [restrictSeq]
  | cons e E ih =>
    have h := removeNth_apply p e u
    rcases hr : restrictEvent p e with _ | e'
    · rw [hr] at h
      simp only [applyOpt] at h
      simp only [restrictSeq, List.filterMap_cons, hr, seqCost_cons] at ih ⊢
      calc seqCost f (Fin.removeNth p u) (E.filterMap (restrictEvent p))
          = seqCost f (Fin.removeNth p (e.apply u)) (E.filterMap (restrictEvent p)) := by
            rw [h]
        _ ≤ seqCost f (e.apply u) E := ih _
        _ ≤ eventCost f u e + seqCost f (e.apply u) E := le_add_self
    · rw [hr] at h
      simp only [applyOpt] at h
      simp only [restrictSeq, List.filterMap_cons, hr, seqCost_cons] at ih ⊢
      rw [← h]
      exact add_le_add (eventCost_restrictEvent_le hr f u) (ih _)

/-- **Monotonicity under deleting a position** (Cordonnier and Lafond, Proposition 1). For every
cost function $f$, all copy-number profiles $u$ and $v$ of dimension $n + 1$ and every position
$i$, deleting position $i$ from both profiles does not increase the distance:
$d_f(u, v) \ge d_f(u - \{i\}, v - \{i\})$, where
$u - \{i\} = (u_0, \dots, u_{i-1}, u_{i+1}, \dots, u_n)$ (`Fin.removeNth`). Both sides may be
$\infty$; no hypothesis on $f$ is needed.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, Proposition 1,
https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
theorem distance_removeNth_le (f : CostFunction) (u v : Profile (n + 1)) (i : Fin (n + 1)) :
    distance f (Fin.removeNth i u) (Fin.removeNth i v) ≤ distance f u v := by
  unfold distance
  refine le_iInf₂ fun E hE => ?_
  refine iInf₂_le_of_le (restrictSeq i E) ?_ (seqCost_restrictSeq_le f i u E)
  rw [applySeq_restrictSeq, hE]

/-! ### The staircase lower bound -/

theorem IsUnitCost.isPositive {f : CostFunction} (hf : IsUnitCost f) : IsPositive f := by
  intro c δ
  rcases hf c δ with h | h <;> simp [h]

theorem length_le_seqCost {f : CostFunction} (hf : IsUnitCost f) (u : Profile n)
    (E : List (Event n)) : (E.length : ℕ∞) ≤ seqCost f u E := by
  induction E generalizing u with
  | nil => simp
  | cons e E ih =>
    rw [seqCost_cons, List.length_cons, Nat.cast_succ, add_comm]
    refine add_le_add ?_ (ih _)
    have hmem : e.s ∈ Finset.Icc e.s e.t := Finset.mem_Icc.2 ⟨le_rfl, e.s_le_t⟩
    refine le_trans ?_ (Finset.le_sup (f := fun i => f (u i, e.δ)) hmem)
    rcases hf (u e.s) e.δ with h | h <;> simp [h]

theorem eventCost_any (u : Profile n) (e : Event n) : eventCost any u e = 1 :=
  le_antisymm (Finset.sup_le fun _ _ => le_rfl)
    (Finset.le_sup (f := fun i => any (u i, e.δ)) (Finset.mem_Icc.2 ⟨le_rfl, e.s_le_t⟩))

theorem seqCost_any (u : Profile n) (E : List (Event n)) : seqCost any u E = E.length := by
  induction E generalizing u with
  | nil => simp
  | cons e E ih => rw [seqCost_cons, eventCost_any, ih, List.length_cons, Nat.cast_succ, add_comm]

private theorem exists_neg_of_sum_neg {α : Type*} {L : List α} {g : α → ℤ}
    (h : (L.map g).sum < 0) : ∃ x ∈ L, g x < 0 := by
  induction L with
  | nil => simp at h
  | cons x L ih =>
    rw [List.map_cons, List.sum_cons] at h
    by_cases hx : g x < 0
    · exact ⟨x, by simp, hx⟩
    · obtain ⟨y, hy, hgy⟩ := ih (by omega)
      exact ⟨y, by simp [hy], hgy⟩

private theorem netChange_sub (E : List (Event n)) (i j : Fin n) :
    netChange E i - netChange E j =
      (E.map fun e => (if e.Affects i then e.δ else 0) - (if e.Affects j then e.δ else 0)).sum := by
  induction E with
  | nil => simp
  | cons e E ih =>
    rw [netChange_cons, netChange_cons, List.map_cons, List.sum_cons, ← ih]
    omega

private theorem staircase_length_le {u v : Profile n} (hv : NoNullPosition v) {E : List (Event n)}
    (hE : applySeq u E = v) {a b : Fin n} (hab : IsStaircase (difference u v) a b) :
    (b : ℕ) - a + 1 ≤ E.length := by
  obtain ⟨hle, hpos, hmono⟩ := hab
  subst hE
  have hw : ∀ i, difference u (applySeq u E) i = -netChange E i := by
    intro i
    have := applySeq_eq_add_netChange hv i
    simp only [difference]
    omega
  have hab' : (a : ℕ) ≤ b := hle
  have hb := b.isLt
  let key : Event n → ℕ := fun e =>
    if e.δ < 0 then (if (e.s : ℕ) ≤ a then (a : ℕ) else e.s) else (e.t : ℕ) + 1
  have hcover : Finset.Icc (a : ℕ) b ⊆ (E.map key).toFinset := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    rw [List.mem_toFinset, List.mem_map]
    rcases Nat.eq_or_lt_of_le hq.1 with hqa | hqa
    · subst hqa
      have hneg : netChange E a < 0 := by have := hw a; omega
      obtain ⟨e, he, hlt⟩ := exists_neg_of_sum_neg hneg
      refine ⟨e, he, ?_⟩
      by_cases ha : e.Affects a
      · simp only [ha, ↓reduceIte] at hlt
        have hs : (e.s : ℕ) ≤ a := ha.1
        simp only [key, hlt, ↓reduceIte, hs]
      · simp [ha] at hlt
    · have hq2 : q < n := by omega
      have hq1 : q - 1 < n := by omega
      have hmem1 : (⟨q - 1, hq1⟩ : Fin n) ∈ Set.Icc a b :=
        ⟨Fin.le_def.2 (show (a : ℕ) ≤ q - 1 by omega),
          Fin.le_def.2 (show q - 1 ≤ (b : ℕ) by omega)⟩
      have hmem2 : (⟨q, hq2⟩ : Fin n) ∈ Set.Icc a b :=
        ⟨Fin.le_def.2 (show (a : ℕ) ≤ q by omega), Fin.le_def.2 (show q ≤ (b : ℕ) by omega)⟩
      have hlt := hmono hmem1 hmem2 (Fin.lt_def.2 (show q - 1 < q by omega))
      rw [hw, hw] at hlt
      have hdiff : netChange E ⟨q, hq2⟩ - netChange E ⟨q - 1, hq1⟩ < 0 := by omega
      rw [netChange_sub] at hdiff
      obtain ⟨e, he, hneg⟩ := exists_neg_of_sum_neg hdiff
      refine ⟨e, he, ?_⟩
      have hp : e.Affects ⟨q, hq2⟩ ↔ (e.s : ℕ) ≤ q ∧ q ≤ e.t := Iff.rfl
      have hq' : e.Affects ⟨q - 1, hq1⟩ ↔ (e.s : ℕ) ≤ q - 1 ∧ q - 1 ≤ e.t := Iff.rfl
      by_cases h1 : e.Affects ⟨q, hq2⟩ <;> by_cases h2 : e.Affects ⟨q - 1, hq1⟩
      · simp [h1, h2] at hneg
      · simp only [h1, h2, ↓reduceIte, sub_zero] at hneg
        obtain ⟨hs1, ht1⟩ := hp.1 h1
        have hs2 : q - 1 < e.s := by
          by_contra hc
          exact h2 (hq'.2 ⟨by omega, by omega⟩)
        have hsq : (e.s : ℕ) = q := by omega
        simp only [key, hneg, ↓reduceIte]
        split_ifs <;> omega
      · simp only [h1, h2, ↓reduceIte, zero_sub] at hneg
        obtain ⟨hs1, ht1⟩ := hq'.1 h2
        have ht2 : (e.t : ℕ) < q := by
          by_contra hc
          exact h1 (hp.2 ⟨by omega, by omega⟩)
        have hδ : ¬ e.δ < 0 := by omega
        simp only [key, hδ, ↓reduceIte]
        omega
      · simp [h1, h2] at hneg
  have hcard := Finset.card_le_card hcover
  rw [Nat.card_Icc] at hcard
  have h2 := List.toFinset_card_le (E.map key)
  rw [List.length_map] at h2
  omega

/-- **Staircase lower bound** (Cordonnier and Lafond, Lemma 1). Let $f$ be a unit-cost function and
let $u$ and $v$ be copy-number profiles of the same dimension, $v$ without null positions. If the
difference vector $w = u - v$ has a staircase $[a, b]$, that is $0 < w_a < w_{a+1} < \dots < w_b$,
of length $k = b - a + 1$, then $d_f(u, v) \ge k$. The source also assumes that $u$ has no null
position; when $u$ has one, no sequence transforms $u$ into $v$ and $d_f(u, v) = \infty$.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, Lemma 1,
https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
theorem le_distance_of_isStaircase {f : CostFunction} (hf : IsUnitCost f) {u v : Profile n}
    (hv : NoNullPosition v) {a b : Fin n} (hab : IsStaircase (difference u v) a b) :
    (((b : ℕ) - a + 1 : ℕ) : ℕ∞) ≤ distance f u v := by
  unfold distance
  refine le_iInf₂ fun E hE => le_trans ?_ (length_le_seqCost hf u E)
  exact_mod_cast staircase_length_le hv hE hab

/-- **Optimal sequences exist.** For every cost function $f$ and copy-number profiles $u$ and $v$,
if some sequence of events transforms $u$ into $v$, then some sequence $E$ with
$u\langle E\rangle = v$ has cost exactly $d_f(u, v)$: the infimum defining the distance is a
minimum.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Minimum cost
transformations", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889). -/
theorem exists_seqCost_eq_distance (f : CostFunction) {u v : Profile n}
    (h : ∃ E, applySeq u E = v) : ∃ E, applySeq u E = v ∧ seqCost f u E = distance f u v := by
  obtain ⟨E₀, hE₀⟩ := h
  have : Nonempty {E : List (Event n) // applySeq u E = v} := ⟨⟨E₀, hE₀⟩⟩
  obtain ⟨⟨E, hE⟩, hmin⟩ :=
    ciInf_mem (fun E : {E : List (Event n) // applySeq u E = v} => seqCost f u E.1)
  refine ⟨E, hE, ?_⟩
  rw [distance, iInf_subtype']
  exact hmin

/-! ### The named cost functions -/

theorem isUnitCost_mdc : IsUnitCost mdc := by
  intro c δ
  unfold mdc
  split_ifs <;> simp

theorem isUnitCost_dbl : IsUnitCost dbl := by
  intro c δ
  unfold dbl
  split_ifs <;> simp

theorem isUnitCost_any : IsUnitCost any :=
  fun _ _ => Or.inl rfl

theorem isUnitCost_onlyDeletions : IsUnitCost onlyDeletions := by
  intro c δ
  unfold onlyDeletions
  split_ifs <;> simp

theorem isDeletionPermissive_dbl : IsDeletionPermissive dbl := by
  intro c δ hδ
  have : (c : ℤ) + δ ≤ 2 * c := by omega
  simp [dbl, this]

theorem isDeletionPermissive_any : IsDeletionPermissive any :=
  fun _ _ _ => rfl

theorem isDeletionPermissive_onlyDeletions : IsDeletionPermissive onlyDeletions := by
  intro c δ hδ
  simp [onlyDeletions, hδ]

theorem not_isDeletionPermissive_mdc : ¬ IsDeletionPermissive mdc := by
  intro h
  have := h 0 (-2) (by decide)
  simp [mdc] at this

end Domains.Biology.CancerGenomics.CopyNumberProfileTransformation
