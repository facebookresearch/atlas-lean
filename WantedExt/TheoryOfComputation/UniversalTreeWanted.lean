/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Universal trees
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Notation

@[expose] public section

namespace Cslib.UniversalTreeWanted

/-!
# Universal trees

An ordered rooted tree of height `h` has all its leaves at depth `h`: a
tree of height `0` is a leaf, and a tree of height `h + 1` is a nonempty
finite ordered list of trees of height `h`. The *size* of a tree is its number
of leaves. A tree *embeds* into another when both are leaves, or when
the children of the first embed, in order, into a subsequence of the
children of the second. A tree is *(n, h)-universal* when every tree of
size `n` and height `h` embeds into it.

The complete tree of height `h` in which every internal node has exactly
`n` children is `(n, h)`-universal and has size `n ^ h`. Following the
sources, where `n` counts vertices of a parity game, `n` is taken
positive; the height claim needs this, since over `n = 0` the complete
tree of positive height is the childless node `.node []`, which has no
height.
-/

/-- **Ordered rooted trees.** A tree is a leaf, or an internal node carrying a
finite ordered list of children. -/
public inductive Tree : Type
  | leaf : Tree
  | node : List Tree → Tree

/-- **Height of a tree.** A leaf has height `0`, and a node has height
`h + 1` when it has a nonempty list of children, all of height `h`, so
that all leaves sit at the same depth `h`. -/
public inductive HasHeight : Tree → ℕ → Prop
  | leaf : HasHeight .leaf 0
  | node {ts : List Tree} {h : ℕ} (hne : ts ≠ []) (hall : ∀ t ∈ ts, HasHeight t h) :
      HasHeight (.node ts) (h + 1)

/-- **Size of a tree.** The size of a tree is its number of leaves: `1` for a
leaf, and the sum of the children's sizes for a node. -/
public def Tree.size : Tree → ℕ
  | .leaf => 1
  | .node ts => (ts.map size).sum

/-- **Embedding of trees.** A leaf embeds into a leaf, and a node with
children `ts` embeds into a node with children `Ts` when there is a
strictly monotone index map `f`, picking out indices
`i_1 < ⋯ < i_k`, such that each child `ts[j]` embeds into `Ts[f j]`.
Source: N. Fijalkow (ed.), *Games on Graphs*, Chapter 2, Section 2.5;
W. Czerwiński, L. Daviaud, N. Fijalkow, M. Jurdziński, R. Lazić and
P. Parys, "Universal trees grow inside separating automata", *SODA
2019*, Section 2. -/
public inductive Embeds : Tree → Tree → Prop
  | leaf : Embeds .leaf .leaf
  | node {ts Ts : List Tree} (f : Fin ts.length → Fin Ts.length)
      (hmono : ∀ a b, a < b → f a < f b) (h : ∀ j, Embeds ts[j] Ts[f j]) :
      Embeds (.node ts) (.node Ts)

/-- **Universal trees.** A tree is `(n, h)`-universal when every tree of size
`n` and height `h` embeds into it.
Source: N. Fijalkow (ed.), *Games on Graphs*, Chapter 2, Definition 2.2;
W. Czerwiński et al., "Universal trees grow inside separating automata",
*SODA 2019*, Section 2. -/
public def IsUniversal (n h : ℕ) (T : Tree) : Prop :=
  ∀ t : Tree, HasHeight t h → t.size = n → Embeds t T

/-- **Complete trees.** The complete tree of height `h` in which every internal
node has exactly `n` children: a leaf at height `0`, and `n` copies of the
complete tree of height `h` below the root otherwise. -/
public def completeTree : (n : ℕ) → (h : ℕ) → Tree
  | _, 0 => .leaf
  | n, h + 1 => .node (List.replicate n (completeTree n h))

/-- **Complete trees are universal.** For `0 < n`, the complete tree of height
`h` in which every internal node has exactly `n` children has height `h`, is
`(n, h)`-universal, and has size `n ^ h`. The positivity hypothesis `0 < n`
follows the sources, where `n` counts vertices of a parity game; without it the
height claim fails (for `n = 0` and `h ≥ 1`, `completeTree 0 h = .node []` has no
children, hence no height `h`).
Source: N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to
Algorithms*, Cambridge University Press, 2026,
doi:10.1017/9781009500678 (numbering of arXiv:2305.10546v2, 2025),
Chapter 2 (J. Fearnley and N. Fijalkow, "Parity games"), Section 2.5
and Definition 2.2; W. Czerwiński, L. Daviaud, N. Fijalkow,
M. Jurdziński, R. Lazić and P. Parys, "Universal trees grow inside
separating automata: quasi-polynomial lower bounds for parity games",
*Proceedings of the 30th ACM-SIAM SODA*, 2019, arXiv:1807.10546v2,
Section 2. -/
public theorem_wanted complete_tree_universal {n h : ℕ} (hn : 0 < n) :
    HasHeight (completeTree n h) h ∧
      IsUniversal n h (completeTree n h) ∧
      (completeTree n h).size = n ^ h

end Cslib.UniversalTreeWanted
