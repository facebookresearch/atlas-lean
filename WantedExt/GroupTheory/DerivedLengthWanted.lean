/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Order.Bounds.Defs

@[expose] public section

namespace WantedExt.GroupTheory.DerivedLength

/-- **Derived length of a solvable group.** For a solvable group $G$, its derived length,
also called its solvable length, is the least natural number $n$ such that $G^{(n)} = 1$.
Its defining conditions are $G^{(n)} = 1$ and $n \le k$ for every natural number $k$ with
$G^{(k)} = 1$. Here $G^{(0)} = G$ and $G^{(k+1)} = [G^{(k)}, G^{(k)}]$; the trivial subgroup
is represented by `⊥`.

Sources: K. Conrad, *Subgroup series I*, author's PDF generated 18 June 2025, Section 5,
p. 14, <https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries1.pdf>; J. S. Milne,
*Group Theory*, version 4.01 (2025), Chapter 6, "Solvable groups", p. 93,
<https://www.jmilne.org/math/CourseNotes/GT.pdf>. -/
public def_wanted derivedLength (G : Type*) [Group G] [Group.IsSolvable G] :
    {n : ℕ // IsLeast {k : ℕ | Subgroup.derivedSeries G k = ⊥} n}

end WantedExt.GroupTheory.DerivedLength
