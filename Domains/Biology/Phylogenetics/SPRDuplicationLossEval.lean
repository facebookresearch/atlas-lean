/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount

/-!
# Duplication and loss at an SPR regraft

Species and gene trees are drawn with ordered children to give their vertices addresses:
`false` is a left step and `true` a right step. Species labels are distinct; gene labels may
repeat. Losses are counted in the restriction to the labels of the **whole** gene tree,
not in the restriction to the descendants of the particular gene vertex being scored.
-/

@[expose] public section

namespace Phylogenetics.Reconciliation

open MathlibExt.Biology.Phylogenetics.TreeCount (PlaneTree)

/-- Loss at a binary gene fork with child images at addresses `p` and `q` in the
leaf-induced species tree. After deleting their common prefix (the LCA address), let
`i,j` be the two suffix lengths. The loss is zero if both vanish and otherwise
`|i-1| + |j-1|`. The recursion removes common steps before counting the two suffixes.

Sources: M. S. Bansal, J. G. Burleigh and O. Eulenstein, BMC Bioinformatics 11 (2010),
S42, Definitions 1 and 4, doi:10.1186/1471-2105-11-S1-S42. -/
def forkLoss : List Bool → List Bool → Nat
  | [], [] => 0
  | [], _ :: q => q.length + 1
  | _ :: p, [] => p.length + 1
  | a :: p, b :: q => if a = b then forkLoss p q else p.length + q.length

/-- For a pruned subtree `v`, a remaining tree `u` after suppressing the unary vertex,
and a valid address `p` in `u`, insert `v` above the vertex at `p`. The new parent has
`v` as its left child. The empty address regrafts above the root (on the planted edge);
an address past a leaf gives `none`.

Sources: M. S. Bansal, J. G. Burleigh and O. Eulenstein, BMC Bioinformatics 11 (2010),
S42, Definitions 6–7, doi:10.1186/1471-2105-11-S1-S42. -/
def regraftAt? {α : Type*} (v : PlaneTree α) : List Bool → PlaneTree α → Option (PlaneTree α)
  | [], t => some (.node v t)
  | false :: p, .node l r => (regraftAt? v p l).map (.node · r)
  | true :: p, .node l r => (regraftAt? v p r).map (.node l ·)
  | _ :: _, .leaf _ => none

/-- For a uniquely leaf-labeled species tree `s` and a comparable gene tree `g` on labels
with decidable equality, score the subtree at gene address `p`. The triple gives its total
duplications, total losses, and the local losses at its root. Restrict `s` to the labels of
*all* of `g`, suppressing unary vertices. Each gene fork contributes one duplication if its
LCA equals a child's image, and `forkLoss` losses. A leaf contributes zero to both counts.
Return `none` for an invalid address, an empty restriction, or a missing label in the subtree.

Sources: M. S. Bansal, J. G. Burleigh and O. Eulenstein, BMC Bioinformatics 11 (2010),
S42, Definitions 1–5, doi:10.1186/1471-2105-11-S1-S42. -/
def scoreAt? {α : Type*} [DecidableEq α] (s g : PlaneTree α) (p : List Bool) :
    Option (Nat × Nat × Nat) :=
  match restrictTree (fun a => decide (a ∈ g.leaves)) s, subtreeAt p g with
  | some t, some h => (evaluate t h).map fun (_, d, l, localL) => (d, l, localL)
  | _, _ => none
where
  restrictTree (keep : α → Bool) : PlaneTree α → Option (PlaneTree α)
    | .leaf a => if keep a then some (.leaf a) else none
    | .node l r =>
      match restrictTree keep l, restrictTree keep r with
      | some l', some r' => some (.node l' r')
      | l', none => l'
      | none, r' => r'
  subtreeAt : List Bool → PlaneTree α → Option (PlaneTree α)
    | [], t => some t
    | false :: q, .node l _ => subtreeAt q l
    | true :: q, .node _ r => subtreeAt q r
    | _ :: _, .leaf _ => none
  leafAddress (a : α) : PlaneTree α → Option (List Bool)
    | .leaf b => if a = b then some [] else none
    | .node l r =>
      match leafAddress a l with
      | some q => some (false :: q)
      | none => (leafAddress a r).map (true :: ·)
  commonPath : List Bool → List Bool → List Bool
    | a :: q, b :: r => if a = b then a :: commonPath q r else []
    | _, _ => []
  evaluate (t : PlaneTree α) : PlaneTree α → Option (List Bool × Nat × Nat × Nat)
    | .leaf a => do return (← leafAddress a t, 0, 0, 0)
    | .node l r => do
      let (b, db, lb, _) ← evaluate t l
      let (c, dc, lc, _) ← evaluate t r
      let a := commonPath b c
      let dup := if a = b ∨ a = c then 1 else 0
      let loss := forkLoss b c
      return (a, db + dc + dup, lb + lc + loss, loss)

/-- For arbitrary addresses `r` and `a`, consider the mixed gene fork whose child images lie
at `r` in the red subtree `R` and `a` in `A`. Moving `R` from `(R,(A,B))` to `(A,(R,B))`
leaves its local loss unchanged: one root-to-image distance grows by one and the other shrinks
by one, and both images remain strictly below their LCA.

Sources: Derived here from Bansal, Burleigh and Eulenstein, BMC Bioinformatics 11 (2010),
S42, Definitions 4 and 7; compare Lemma 8(1), doi:10.1186/1471-2105-11-S1-S42. -/
theorem forkLoss_rootSideRegraft (r a : List Bool) :
    forkLoss (true :: false :: r) (false :: a) = forkLoss (false :: r) (true :: false :: a) := by
  change (r.length + 1) + a.length = r.length + (a.length + 1)
  exact (Nat.add_right_comm _ 1 _).trans (Nat.add_assoc _ _ 1)

end Phylogenetics.Reconciliation
