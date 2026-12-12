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
Languages and Systems* 15(4):575–631, 1993, Section 3.3, the definition of `T`. `Ty`, `Label`
and `Tree` are fixed in `CSLibExt.Languages.LambdaCalculus.AmadioCardelli`. This requests the
tree-expansion construction itself.
-/

@[expose] public noncomputable section

namespace Cslib.Languages.LambdaCalculus.AmadioCardelli

/-- The tree expansion `T α` of a recursive type `α`, by induction on the path length and the
number of leading `mu`s unfolded: `(T (.arr a b)).label []` is `some Label.arr`, and for every
path `π`, `(T (.arr a b)).label (0 :: π) = (T a).label π` and
`(T (.arr a b)).label (1 :: π) = (T b).label π`; `T (.var n)`, `T .bot` and `T .top` each label
the root path `[]` alone, with `some (Label.var n)`, `some Label.bot` and `some Label.top`;
`T (.mu a)` labels only the root path, with `some Label.bot`, when `a` is `n` nested `Ty.mu`s
around `Ty.var n` for some `n : ℕ` (that is, `a = Nat.iterate Ty.mu n (Ty.var n)`), so that its
innermost variable is the one `.mu a` itself binds, and unfolding `.mu a` reaches this shape with
a strictly larger `n` at every step without ever exposing `Label.bot`, `Label.top` or
`Label.arr`; and `T (.mu a) = T a.unfold` otherwise. -/
def_wanted treeExpansion : Ty → Tree

end Cslib.Languages.LambdaCalculus.AmadioCardelli
