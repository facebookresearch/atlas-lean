/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsDefs
public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Karp.ThreeSat

/-!
# Karp reductions on the canonical classes: 3SAT to EXACT COVER BY 3-SETS

Specification module for 3SAT ≤ EXACT COVER BY 3-SETS on `MetaMathlibExt.ComplexityTheory`. It
fixes the pure reduction into the canonical language
`MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets.exactCoverBy3SetsDec`; the correctness
proof is `ExactCoverBy3SetsCorrect`, and the machine and polynomial time are separate components.
The construction and its proof are derived here.

A CNF formula with clauses `C₀, …, C_{m-1}` has `L` literal occurrences (`occs`, in formula
order); occurrence `o` has a clause index, a variable and a polarity. The universe has `6L`
elements, in three parties of `2L`:

* `o`, `L + c` and `L + m + w` for occurrences `o`, clauses `c` and fillers `w < L - m`;
* `2L + o`, `3L + c` and `3L + m + w`;
* `4L + 2o + b` for occurrences `o` and `b ∈ {0, 1}`, the two tokens of `o`.

`nextOcc φ o` is the next occurrence of the variable of `o` after `o`, and the first occurrence
of that variable after its last one, so the occurrences of each variable form one cycle.

* `varTriple φ o b`: `{o', 2L + o, 4L + 2o + [b = false]}`, where `o' = nextOcc φ o` if `b` holds
  and `o' = o` otherwise. Each occurrence takes exactly one of its two variable triples, and the
  first elements force the same value `b` all around a cycle; the triple leaves the token
  `4L + 2o + [b]` free.
* `clauseTriple φ o`: `{L + c, 3L + c, 4L + 2o + [p]}` for occurrence `o` in clause `c` with
  polarity `p`. A clause can take it only when its literal is true.
* `wasteTriple φ w o b`: `{L + m + w, 3L + m + w, 4L + 2o + [b]}`, for every filler and token; the
  fillers absorb the `L - m` tokens left free.

`reduceX3CData` sends undecodable input, and a formula with an empty clause or a clause of more
than three literals, to `noX3C`; the empty formula to `yesX3C`; and any other formula to the
construction, with `q = 2L`. `reduceX3C` encodes the instance with the canonical bitstring
encoding.
-/

@[expose] public section

namespace Cslib.Complexity.Karp

open Cslib.CookLevin Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets

/-- **Variable of a literal occurrence.** For a CNF formula $\varphi$ and a natural number $o$,
the variable index of the $o$-th literal occurrence of $\varphi$, counted in formula order from
$0$; it is $0$ when $\varphi$ has at most $o$ occurrences.

Source: derived here. -/
def occVar (φ : CNF) (o : ℕ) : ℕ := ((occs φ).getD o (0, 0, false)).2.1

/-- **Polarity of a literal occurrence.** For a CNF formula $\varphi$ and a natural number $o$,
the polarity of the $o$-th literal occurrence of $\varphi$, counted in formula order from $0$; it
is false when $\varphi$ has at most $o$ occurrences.

Source: derived here. -/
def occPol (φ : CNF) (o : ℕ) : Bool := ((occs φ).getD o (0, 0, false)).2.2

/-- **Clause of a literal occurrence.** For a CNF formula $\varphi$ and a natural number $o$, the
index of the clause holding the $o$-th literal occurrence of $\varphi$, counted in formula order
from $0$; it is $0$ when $\varphi$ has at most $o$ occurrences.

Source: derived here. -/
def occClause (φ : CNF) (o : ℕ) : ℕ := ((occs φ).getD o (0, 0, false)).1

/-- **Occurrences of a variable.** For a CNF formula $\varphi$ with $L$ literal occurrences and a
natural number $x$, the increasing list of the positions $o < L$ whose occurrence has variable
index $x$.

Source: derived here. -/
def varPositions (φ : CNF) (x : ℕ) : List ℕ :=
  (List.range (occs φ).length).filter fun o => occVar φ o == x

/-- **Next occurrence of the same variable.** For a CNF formula $\varphi$ and a natural number
$o$, let $o_0 < \dots < o_{k-1}$ be the positions of the occurrences of the variable
$\mathrm{occVar}(\varphi, o)$. If $o = o_i$, the result is $o_{i+1}$ for $i + 1 < k$ and $o_0$ for
$i = k - 1$. Otherwise it is $o_{1 \bmod k}$ if $k \ge 1$, and $o$ if $k = 0$.

Source: derived here. -/
def nextOcc (φ : CNF) (o : ℕ) : ℕ :=
  let l := varPositions φ (occVar φ o)
  l.getD ((l.idxOf o + 1) % l.length) o

/-- **Variable triple.** For a CNF formula $\varphi$ with $L$ literal occurrences, a position $o$
and a value $b$, the list $[o', 2L + o, 4L + 2o + t]$, where $o'$ is the next occurrence of the
same variable after $o$ (`nextOcc`) if $b$ is true and $o$ otherwise, and $t$ is $0$ if $b$ is
true and $1$ otherwise.

Source: derived here. -/
def varTriple (φ : CNF) (o : ℕ) (b : Bool) : List ℕ :=
  [if b then nextOcc φ o else o, 2 * (occs φ).length + o,
    4 * (occs φ).length + 2 * o + (!b).toNat]

/-- **Clause triple.** For a CNF formula $\varphi$ with $L$ literal occurrences and a position
$o$ whose occurrence lies in clause $c$ with polarity $p$, the list $[L + c, 3L + c, 4L + 2o + t]$,
where $t$ is $1$ if $p$ is true and $0$ otherwise.

Source: derived here. -/
def clauseTriple (φ : CNF) (o : ℕ) : List ℕ :=
  [(occs φ).length + occClause φ o, 3 * (occs φ).length + occClause φ o,
    4 * (occs φ).length + 2 * o + (occPol φ o).toNat]

/-- **Filler triple.** For a CNF formula $\varphi$ with $m$ clauses and $L$ literal occurrences,
natural numbers $w$ and $o$ and a value $b$, the list $[L + m + w, 3L + m + w, 4L + 2o + t]$, where
$t$ is $1$ if $b$ is true and $0$ otherwise.

Source: derived here. -/
def wasteTriple (φ : CNF) (w o : ℕ) (b : Bool) : List ℕ :=
  [(occs φ).length + φ.length + w, 3 * (occs φ).length + φ.length + w,
    4 * (occs φ).length + 2 * o + b.toNat]

/-- **Triples of the construction.** For a CNF formula $\varphi$ with $m$ clauses and $L$ literal
occurrences: for each position $o < L$ in turn, the variable triples of $o$ for false and true and
the clause triple of $o$; then, for each $w < L - m$ and each position $o < L$, the filler triples
of $w$ and $o$ for false and true.

Source: derived here. -/
def x3cTriples (φ : CNF) : List (List ℕ) :=
  ((List.range (occs φ).length).flatMap fun o =>
      [varTriple φ o false, varTriple φ o true, clauseTriple φ o]) ++
    (List.range ((occs φ).length - φ.length)).flatMap fun w =>
      (List.range (occs φ).length).flatMap fun o =>
        [wasteTriple φ w o false, wasteTriple φ w o true]

/-- **The construction.** For a CNF formula $\varphi$ with $L$ literal occurrences, the EXACT
COVER BY 3-SETS instance with $q = 2L$, so with universe $\{0, \dots, 6L - 1\}$, and the triples
of `x3cTriples`.

Source: derived here. -/
def x3cOfCNF (φ : CNF) : ExactCoverBy3SetsInstance :=
  (2 * (occs φ).length, x3cTriples φ)

/-- **A fixed yes-instance.** The EXACT COVER BY 3-SETS instance with $q = 1$ and the single
triple $\{0, 1, 2\}$.

Source: derived here. -/
def yesX3C : ExactCoverBy3SetsInstance := (1, [[0, 1, 2]])

/-- **A fixed no-instance.** The EXACT COVER BY 3-SETS instance with $q = 2$ and the triples
$\{0, 1, 2\}$, $\{0, 3, 4\}$, $\{1, 3, 5\}$: covering $2$ and $4$ needs the first two, which share
$0$.

Source: derived here. -/
def noX3C : ExactCoverBy3SetsInstance := (2, [[0, 1, 2], [0, 3, 4], [1, 3, 5]])

/-- **Clauses the construction accepts.** For a CNF formula $\varphi$, this Boolean test holds
exactly when every clause of $\varphi$ is nonempty and has at most three literals.

Source: derived here. -/
def clausesOk (φ : CNF) : Bool := φ.all fun C => !C.isEmpty && decide (C.length ≤ 3)

/-- **The reduction on instances.** A bit string that does not decode to a CNF formula, or that
decodes to a formula with an empty clause or a clause of more than three literals, goes to the
fixed no-instance; the code of the empty formula goes to the fixed yes-instance; the code of any
other formula $\varphi$ goes to the construction for $\varphi$.

Source: derived here. -/
def reduceX3CData (x : List Bool) : ExactCoverBy3SetsInstance :=
  match decodeCNF x with
  | none => noX3C
  | some φ => if φ.isEmpty then yesX3C else if clausesOk φ then x3cOfCNF φ else noX3C

/-- **The 3SAT to EXACT COVER BY 3-SETS reduction on bit strings.** A bit string is sent to the
canonical bitstring encoding of its image under the reduction on instances (`reduceX3CData`).

Source: derived here. -/
def reduceX3C (x : List Bool) : List Bool :=
  MetaMathlibExt.BitstringEncoding.bitEncode (reduceX3CData x)

end Cslib.Complexity.Karp
