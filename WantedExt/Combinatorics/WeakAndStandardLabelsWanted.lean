/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Set.Defs

namespace WantedExt.Combinatorics.WeakAndStandardLabelsWanted

/-- **Weak labellings.** A labelling `lab : α → ℤ` of atoms `α` is weakly labelled when it
assigns a different integer to each atom, that is, `Function.Injective lab`.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed.,
Cambridge University Press, 2009, Definition II.1, p. 96,
<https://ac.cs.princeton.edu/home/AC.pdf>. -/
def IsWeaklyLabelled {α : Type*} (lab : α → ℤ) : Prop :=
  Function.Injective lab

/-- **Well-labelled structures (standard labellings).** Let `α` be the finite type of atoms
of a labelled structure (`Fintype α`), of size `n = Fintype.card α`. A labelling
`lab : α → ℤ` is well-labelled (standard) when it is weakly labelled and the integers used
are exactly `[n] = {1, …, n}`, that is,
`Function.Injective lab ∧ Set.range lab = Set.Icc (1 : ℤ) (n : ℤ)`; `[0] = ∅`.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed.,
Cambridge University Press, 2009, Definition II.1, p. 96; §II.2.1, pp. 100–101;
§II.2.2, pp. 104–105, <https://ac.cs.princeton.edu/home/AC.pdf>. -/
public def_wanted IsWellLabelled {α : Type*} [Fintype α] (lab : α → ℤ) :
    { p : Prop //
      p ↔ IsWeaklyLabelled lab ∧ Set.range lab = Set.Icc (1 : ℤ) (Fintype.card α : ℤ) }

end WantedExt.Combinatorics.WeakAndStandardLabelsWanted
