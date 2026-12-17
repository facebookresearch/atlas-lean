/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.OrderedSetPartition
public import Mathlib.Data.Finset.Attach
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Defs

namespace MetaMathlibExt

@[expose] public section

/-- **Surjections and ordered fibres.** Let $V$ be a finite set of labels and write
$[r] = \{0, \dots, r - 1\}$ (`Fin r`), so that $[0] = \varnothing$. Taking the fibres in target
order, that is, sending a surjection $f : V \twoheadrightarrow [r]$ to the list
$(f^{-1}(0), \dots, f^{-1}(r - 1))$, gives a bijection from surjections $V \twoheadrightarrow [r]$
to ordered partitions of $V$ into $r$ nonempty blocks (`IsOrderedSetPartition V blocks` with
`blocks.length = r`). At $r = 0$, each side is a singleton if $V$ is empty and empty otherwise.

The page numbers the target $1, \dots, r$; here it is $0, \dots, r - 1$, the same order.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University
Press, 2009, §II.3.1, pp. 107–108: an $r$-surjection on $[1 \,..\, n]$ is determined by the
ordered tuple of its preimage sets, which are disjoint, nonempty and cover $[1 \,..\, n]$, so a
surjection is a sequence of nonempty sets (Eq. (9), Fig. II.4); and p. 109, Eq. (15), for the
empty surjection. The source treats the labels $[1 \,..\, n]$; the statement for an arbitrary
finite label set is derived here. -/
public theorem_wanted surjection_orderedFibres {α : Type*} [DecidableEq α] (V : Finset α)
    (r : ℕ) :
    (∃ e : {f : V → Fin r // Function.Surjective f} ≃
        {blocks : List (Finset α) // IsOrderedSetPartition V blocks ∧ blocks.length = r},
      ∀ f, (e f : List (Finset α)) =
        List.ofFn fun j : Fin r =>
          (V.attach.filter fun v => f.1 v = j).map (Function.Embedding.subtype (· ∈ V))) ∧
    (r = 0 →
      (V = ∅ →
        Nonempty (Unique {f : V → Fin r // Function.Surjective f}) ∧
          Nonempty (Unique
            {blocks : List (Finset α) // IsOrderedSetPartition V blocks ∧ blocks.length = r})) ∧
      (V ≠ ∅ →
        IsEmpty {f : V → Fin r // Function.Surjective f} ∧
          IsEmpty
            {blocks : List (Finset α) // IsOrderedSetPartition V blocks ∧ blocks.length = r}))

end

end MetaMathlibExt
