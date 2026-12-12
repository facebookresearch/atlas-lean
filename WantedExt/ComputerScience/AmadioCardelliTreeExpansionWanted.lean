/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LambdaCalculus.AmadioCardelli

/-!
# The tree expansion of a recursive type

R. M. Amadio and L. Cardelli, "Subtyping recursive types", *ACM Transactions on Programming
Languages and Systems* 15(4):575–631, 1993, Section 3.3 (the definition of `T` and
Remarks 3.3.1–3.3.4). `Ty`, `Label` and `Tree` are fixed in
`CSLibExt.Languages.LambdaCalculus.AmadioCardelli`. This requests the tree-expansion
construction itself.
-/

@[expose] public noncomputable section

namespace WantedExt.ComputerScience.AmadioCardelliTreeExpansionWanted

open Cslib.Languages.LambdaCalculus.AmadioCardelli

/-- The tree expansion `T α` of a recursive type `α`, by induction on the path length and the
number of leading `mu`s unfolded: `(T (.arr a b)).label []` is `some Label.arr`, and for every
path `π`, `(T (.arr a b)).label (0 :: π) = (T a).label π` and
`(T (.arr a b)).label (1 :: π) = (T b).label π`; `T (.var n)`, `T .bot` and `T .top` each label
the root path `[]` alone, with `some (Label.var n)`, `some Label.bot` and `some Label.top`;
`T (.mu a)` labels only the root path, with `some Label.bot`, when `a` has the form
`Ty.mu (Ty.mu ⋯ (Ty.mu (Ty.var 0)))`, each bound variable left unused by its own body (so that
unfolding `.mu a` forever reproduces `.mu a` itself, up to renaming, without ever exposing
`Label.bot`, `Label.top` or `Label.arr`), and `T (.mu a) = T a.unfold` otherwise. -/
def_wanted treeExpansion : Ty → Tree

end WantedExt.ComputerScience.AmadioCardelliTreeExpansionWanted
