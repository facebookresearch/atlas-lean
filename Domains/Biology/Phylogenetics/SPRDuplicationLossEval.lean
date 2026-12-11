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

private def restrictTree {α : Type*} (keep : α → Bool) : PlaneTree α → Option (PlaneTree α)
  | .leaf a => if keep a then some (.leaf a) else none
  | .node l r =>
    match restrictTree keep l, restrictTree keep r with
    | some l', some r' => some (.node l' r')
    | l', none => l'
    | none, r' => r'

private def leafAddress {α : Type*} [DecidableEq α] (a : α) : PlaneTree α → Option (List Bool)
  | .leaf b => if a = b then some [] else none
  | .node l r =>
    match leafAddress a l with
    | some p => some (false :: p)
    | none => (leafAddress a r).map (true :: ·)

private def commonPath : List Bool → List Bool → List Bool
  | a :: p, b :: q => if a = b then a :: commonPath p q else []
  | _, _ => []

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

private structure Score where
  image : List Bool
  duplications : Nat
  losses : Nat
  localLoss : Nat

private def evaluate {α : Type*} [DecidableEq α] (s : PlaneTree α) :
    PlaneTree α → Option Score
  | .leaf a => do return ⟨← leafAddress a s, 0, 0, 0⟩
  | .node l r => do
    let b ← evaluate s l
    let c ← evaluate s r
    let a := commonPath b.image c.image
    let dup := if a = b.image ∨ a = c.image then 1 else 0
    let loss := forkLoss b.image c.image
    return ⟨a, b.duplications + c.duplications + dup, b.losses + c.losses + loss, loss⟩

private def subtreeAt {α : Type*} : List Bool → PlaneTree α → Option (PlaneTree α)
  | [], t => some t
  | false :: p, .node l _ => subtreeAt p l
  | true :: p, .node _ r => subtreeAt p r
  | _ :: _, .leaf _ => none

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

/-- For a uniquely leaf-labeled species tree `s` and a gene tree `g` on labels with decidable
 equality, return the number of duplications and the number of losses under LCA reconciliation.
 The species tree is restricted to the gene labels, suppressing unary vertices. Each internal
 gene vertex is a duplication exactly when it maps to a child's image. The loss sum uses
 `forkLoss` at internal vertices and zero at leaves. Return `none` for a missing gene label.

Sources: M. S. Bansal, J. G. Burleigh and O. Eulenstein, BMC Bioinformatics 11 (2010),
S42, Definitions 1–5, doi:10.1186/1471-2105-11-S1-S42. -/
def duplicationLoss? {α : Type*} [DecidableEq α] (s g : PlaneTree α) : Option (Nat × Nat) := do
  let t ← restrictTree (fun a => decide (a ∈ g.leaves)) s
  let result ← evaluate t g
  return (result.duplications, result.losses)

/-- For a uniquely leaf-labeled species tree `s` and a comparable gene tree `g` on labels with
 decidable equality, give the loss at gene address `p` (zero for a leaf). Restrict `s` to the
 labels of all of `g` before scoring the subtree. Return `none` for an invalid address, an
 empty restriction, or a label missing from `s` in the selected subtree.

Sources: M. S. Bansal, J. G. Burleigh and O. Eulenstein, BMC Bioinformatics 11 (2010),
S42, Definition 4, doi:10.1186/1471-2105-11-S1-S42. -/
def localLoss? {α : Type*} [DecidableEq α] (s g : PlaneTree α) (p : List Bool) : Option Nat := do
  let t ← restrictTree (fun a => decide (a ∈ g.leaves)) s
  let h ← subtreeAt p g
  return (← evaluate t h).localLoss

/-- For arbitrary addresses `r` and `a`, consider the mixed gene fork whose child images lie
at `r` in the red subtree `R` and `a` in `A`. Moving `R` from `(R,(A,B))` to `(A,(R,B))`
leaves its local loss unchanged: one root-to-image distance grows by one and the other shrinks
by one, and both images remain strictly below their LCA.

Sources: Derived here from Bansal, Burleigh and Eulenstein, BMC Bioinformatics 11 (2010),
S42, Definitions 4 and 7; compare Lemma 8(1), doi:10.1186/1471-2105-11-S1-S42. -/
theorem forkLoss_rootSideRegraft (r a : List Bool) :
    forkLoss (true :: false :: r) (false :: a) = forkLoss (false :: r) (true :: false :: a) := by
  change (r.length + 1) + a.length = r.length + (a.length + 1)
  omega

end Phylogenetics.Reconciliation
