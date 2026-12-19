/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Tree.Basic

/-!
# Adjacency forests need not share a duplication order

The forest and the dynamic program below are checked by different procedures. The former walks
individual adjacency trees, then checks a global condition only on their labels and leaves. The
latter fills a table on the product of two gene trees, without inspecting any proposed forest.

In the example the species tree is `(s,(t,(u,v)))`. In `s` the two gene trees have shapes
`X = (A,c), A = (a,b)` and `Y = (P,r), P = (p,q)`; all four forks are duplications. One
adjacency tree starts at `(A,Y)`, the other at `(X,P)`. They have no common pair label. Neither
order of the two root duplications in the absent-state row of Case 6 permits both histories.

Reference: S. Bérard, C. Gallien, B. Boussau, G. J. Szöllősi, V. Daubin and E. Tannier,
*Evolution of gene neighborhoods within reconciled phylogenies*, Bioinformatics 28 (2012),
i382–i388, §§2, 3.3 and 4.2, https://doi.org/10.1093/bioinformatics/bts374.
-/

@[expose] public section

namespace Phylogenetics.AdjacencyForest

/-- An ordered binary gene genealogy. Leaves are extant genes or losses; the two children
of a speciation follow the species children in their order, whereas both children of a
duplication stay in the parent's species. Nodes are occurrences, not subtree shapes.

Sources: Bérard et al. (2012), §2, doi:10.1093/bioinformatics/bts374. -/
inductive GeneTree where
  | extant
  | loss
  | speciation (left right : GeneTree)
  | duplication (left right : GeneTree)
  deriving DecidableEq

/-- A gene-tree node is identified by its family number and the path from the family root;
`false` selects the first child and `true` the second. The empty path denotes the root.

Sources: Bérard et al. (2012), §2 (gene-tree vertices); path encoding used here. -/
structure GeneAddress where
  family : ℕ
  path : List Bool
  deriving DecidableEq, BEq

/-- The address of the indicated child (first for `false`, second for `true`), obtained
by appending one edge to the parent path. At a leaf the resulting address is unoccupied.

Sources: Bérard et al. (2012), §2, doi:10.1093/bioinformatics/bts374. -/
def child (a : GeneAddress) (side : Bool) : GeneAddress :=
  { a with path := a.path ++ [side] }

/-- An ordered representation of an adjacency label by its two gene addresses. Forest
validation compares such pairs up to exchange of the two endpoints.

Sources: Bérard et al. (2012), §2, doi:10.1093/bioinformatics/bts374. -/
abbrev PairLabel := GeneAddress × GeneAddress

/-- Test equality of two adjacency labels as unordered pairs of gene vertices.

Sources: Bérard et al. (2012), §2, doi:10.1093/bioinformatics/bts374. -/
def samePair (p q : PairLabel) : Bool := p == q || (p.1 == q.2 && p.2 == q.1)

/-- A binary species tree (species are paths), gene families given by the species path of
their root and their genealogy, and a list representing the set of observed unordered
extant adjacencies. Family numbers are zero-based positions in the family list.

Sources: Bérard et al. (2012), §2, doi:10.1093/bioinformatics/bts374. -/
structure GeneData where
  speciesTree : BinaryTree Unit
  families : List (List Bool × GeneTree)
  observed : List (GeneAddress × GeneAddress)

/-- All family roots must be species-tree vertices. Extant genes must be in terminal species;
a loss may occur in any species. A duplication keeps both children in the same species and
a speciation sends them to its two different child species. With losses represented as leaves,
these rules assign each vertex the LCA of the extant species below its leaf-species labels.

Sources: Bérard et al. (2012), §2, doi:10.1093/bioinformatics/bts374. -/
def GeneData.reconciled (i : GeneData) : Bool :=
  i.families.all fun (p, t) => ((speciesAt i.speciesTree p).map (fits t)).getD false
where
  speciesAt : BinaryTree Unit → List Bool → Option (BinaryTree Unit)
    | t, [] => some t
    | .nil, _ :: _ => none
    | .node _ l r, d :: ds => speciesAt (if d then r else l) ds
  fits : GeneTree → BinaryTree Unit → Bool
    | .extant, .nil | .loss, _ => true
    | .duplication a b, s => fits a s && fits b s
    | .speciation a b, .node _ l r => fits a l && fits b r
    | _, _ => false

/-- The four gene-vertex events: extant and loss are terminal; speciation and duplication
are binary forks.

Sources: Bérard et al. (2012), §2, doi:10.1093/bioinformatics/bts374. -/
inductive Event where
  | extant | loss | speciation | duplication
  deriving BEq

/-- A gene-tree vertex records its address, its species path, its parent address and
parent species when present, and its gene event.

Sources: Bérard et al. (2012), §2, doi:10.1093/bioinformatics/bts374. -/
structure Vertex where
  address : GeneAddress
  species : List Bool
  parent : Option (GeneAddress × List Bool)
  event : Event

/-- The vertices of family `f` in left-right-root postorder, with species paths obtained
from the family root species by following speciation, but not duplication, edges. A missing
family has an empty vertex list.

Sources: Bérard et al. (2012), §2, doi:10.1093/bioinformatics/bts374. -/
def familyVertices (i : GeneData) (f : ℕ) : List Vertex :=
  match i.families[f]? with
  | none => []
  | some (s, t) => vertices ⟨f, []⟩ s none t
where
  vertices (a : GeneAddress) (s : List Bool) (p : Option (GeneAddress × List Bool)) :
      GeneTree → List Vertex
    | .extant => [⟨a, s, p, .extant⟩]
    | .loss => [⟨a, s, p, .loss⟩]
    | .speciation l r =>
      vertices (child a false) (s ++ [false]) (some (a, s)) l ++
        vertices (child a true) (s ++ [true]) (some (a, s)) r ++ [⟨a, s, p, .speciation⟩]
    | .duplication l r =>
      vertices (child a false) s (some (a, s)) l ++
        vertices (child a true) s (some (a, s)) r ++ [⟨a, s, p, .duplication⟩]

/-- An adjacency history starting at a specified pair: an extant observation, loss of one
or both genes, or a break ends a branch. Speciation follows the matching species children.
A single duplication specifies the duplicating gene (`rightGene`) and its inheriting copy;
a joint duplication specifies a straight or crossed matching of the two pairs of children.

Sources: Bérard et al. (2012), §§2 and 4.3, doi:10.1093/bioinformatics/bts374. -/
inductive Descent where
  | extant | geneLoss | adjacencyLoss | breakage
  | speciation (left right : Descent)
  | single (rightGene copy : Bool) (next : Descent)
  | joint (crossed : Bool) (left right : Descent)

/-- An adjacency tree is rooted at a pair of gene vertices (the gain) and carries its
history of descent. A forest is represented by a list of these trees; their order imposes
no chronology. Labels at all descendants are determined by the root and the descent choices.

Sources: Bérard et al. (2012), §§2 and 4.3, doi:10.1093/bioinformatics/bts374. -/
structure AdjacencyTree where
  root : GeneAddress × GeneAddress
  descent : Descent

/-- The non-break pair labels, extant leaves, and number of breaks of a traced
adjacency history. Pair orientation follows the two endpoints of its root.

Sources: Bérard et al. (2012), §2, doi:10.1093/bioinformatics/bts374. -/
structure Trace where
  labels : List PairLabel
  leaves : List PairLabel
  breaks : ℕ

/-- For a forest of histories represented by `Descent` and natural gain and break costs,
return `some` of its cost exactly when the families are reconciled, each history follows its
gene/species events, non-break labels are pairwise distinct as unordered pairs, and the extant
leaves cover the observed set. Otherwise return `none`. At a joint duplication, `Descent`
uses a perfect matching of the two pairs of gene children: straight (first with first,
second with second) or crossed (first with second, second with first).
There is one gain per rooted tree (a break alone cannot root a tree). It is free for siblings,
for two family roots, or for one family root when the other endpoint's parent is in a different
species. Only paid gains and break leaves contribute to the cost. No relative duplication order
across different trees is imposed.

Sources: Bérard et al. (2012), §§2–3, doi:10.1093/bioinformatics/bts374. -/
def forestCost? (i : GeneData) (gain brk : ℕ) (forest : List AdjacencyTree) : Option ℕ := do
  guard i.reconciled
  let ts ← forest.mapM fun t => do
    let x ← vertex i t.root.1
    let y ← vertex i t.root.2
    let tr ← trace i t.root t.descent
    guard (!tr.labels.isEmpty)
    return (tr, (if paidGain x y then gain else 0) + tr.breaks * brk)
  guard (distinctPairs (ts.flatMap fun t => t.1.labels))
  let observed := ts.flatMap fun t => t.1.leaves
  guard (i.observed.all fun p => observed.any (samePair p))
  return (ts.map Prod.snd).sum
where
  vertex (i : GeneData) (a : GeneAddress) : Option Vertex :=
    (familyVertices i a.family).find? (fun v => v.address == a)
  joinTrace (p : PairLabel) (l r : Trace) : Trace :=
    ⟨p :: (l.labels ++ r.labels), l.leaves ++ r.leaves, l.breaks + r.breaks⟩
  trace (i : GeneData) (p : PairLabel) (h : Descent) : Option Trace := do
    let x ← vertex i p.1
    let y ← vertex i p.2
    guard (x.species == y.species)
    match h with
    | .breakage => return ⟨[], [], 1⟩
    | .extant =>
      guard (x.event == .extant && y.event == .extant && i.observed.any (samePair p))
      return ⟨[p], [p], 0⟩
    | .geneLoss =>
      guard ((x.event == .loss) != (y.event == .loss))
      return ⟨[p], [], 0⟩
    | .adjacencyLoss =>
      guard (x.event == .loss && y.event == .loss)
      return ⟨[p], [], 0⟩
    | .single rightGene copy next =>
      guard ((if rightGene then y else x).event == .duplication)
      let q := if rightGene then (p.1, child p.2 copy) else (child p.1 copy, p.2)
      let t ← trace i q next
      return { t with labels := p :: t.labels }
    | .speciation l r =>
      guard (x.event == .speciation && y.event == .speciation)
      let a ← trace i (child p.1 false, child p.2 false) l
      let b ← trace i (child p.1 true, child p.2 true) r
      return joinTrace p a b
    | .joint crossed l r =>
      guard (x.event == .duplication && y.event == .duplication)
      let a ← trace i (child p.1 false, child p.2 crossed) l
      let b ← trace i (child p.1 true, child p.2 (!crossed)) r
      return joinTrace p a b
  paidGain (x y : Vertex) : Bool :=
    match x.parent, y.parent with
    | none, none => false
    | none, some (_, s) => s == y.species
    | some (_, s), none => s == x.species
    | some (a, _), some (b, _) => a != b
  distinctPairs : List PairLabel → Bool
    | [] => true
    | p :: ps => !(ps.any (samePair p)) && distinctPairs ps

/-- The costs for an absent and a present adjacency in that order, with `⊤` denoting
a forbidden state. Finite costs count with natural gain and break weights.

Sources: Bérard et al. (2012), §4.2, doi:10.1093/bioinformatics/bts374. -/
abbrev Costs := ℕ∞ × ℕ∞

/-- A total table lookup on `GeneData` and two addresses `x,y`, with natural gain and break
costs. Missing addresses or different species return `(⊤,⊤)`. In the setting of §4.2 there
is one adjacency class and two restricted reconciled gene trees whose roots are in the same
species, with one endpoint of each extant adjacency in each tree. For same-species vertices
`x,y`, one from each tree, the result is the paper's `(c₀(x,y), c₁(x,y))` recurrence value;
the function does not test the class hypotheses. It fills pairs in postorder, with infinity
for a forbidden state. At a double duplication the absent row takes the cheaper serial order;
the present row also allows simultaneous duplication with either child matching. These values
are not asserted to minimize cost over unrestricted forests.

Sources: Bérard et al. (2012), §4.2, Cases 1–6, doi:10.1093/bioinformatics/bts374. -/
def decoCosts (i : GeneData) (gain brk : ℕ) (x y : GeneAddress) : ℕ∞ × ℕ∞ :=
  let ys := familyVertices i y.family
  let empty : List (PairLabel × Costs) := []
  let table := (familyVertices i x.family).foldl (init := empty) fun rows u =>
    ys.foldl (init := rows) fun t v =>
      ((u.address, v.address), cell i gain brk (entry t) u v) :: t
  entry table x y
where
  inherited (b : ℕ∞) (z : Costs) : ℕ∞ := min z.2 (z.1 + b)
  gained (g : ℕ∞) (z : Costs) : ℕ∞ := min z.1 (z.2 + g)
  singleCosts (g b : ℕ∞) (l r : Costs) : Costs :=
    (gained g l + gained g r,
     min (min (l.2 + r.1) (l.1 + r.2)) (min (l.2 + r.2 + g) (l.1 + r.1 + b)))
  -- The sixteen simultaneous-duplication rows group by the two possible perfect matchings:
  -- on matching edges a missing copy costs a break; on the other edges a present copy costs a gain.
  jointCost (g b : ℕ∞) (aa bb ab ba : Costs) : ℕ∞ :=
    min (inherited b aa + inherited b bb + gained g ab + gained g ba)
      (gained g aa + gained g bb + inherited b ab + inherited b ba)
  cell (i : GeneData) (g b : ℕ∞) (get : GeneAddress → GeneAddress → Costs)
      (x y : Vertex) : Costs := Id.run do
    let p := x.address
    let q := y.address
    if x.species != y.species then return (⊤, ⊤)
    match x.event, y.event with
    | .loss, _ | _, .loss => return (0, 0)
    | .extant, .extant => return if i.observed.any (samePair (p, q)) then (⊤, 0) else (0, ⊤)
    | .speciation, .speciation =>
      let l := get (child p false) (child q false)
      let r := get (child p true) (child q true)
      return (gained g l + gained g r, inherited b l + inherited b r)
    | .duplication, .duplication =>
      let d₁ := singleCosts g b (get (child p false) q) (get (child p true) q)
      let d₂ := singleCosts g b (get p (child q false)) (get p (child q true))
      let d₁₂ := jointCost g b (get (child p false) (child q false))
        (get (child p true) (child q true)) (get (child p false) (child q true))
        (get (child p true) (child q false))
      return (min d₁.1 d₂.1, min (min d₁.2 d₂.2) d₁₂)
    | .duplication, _ => return singleCosts g b (get (child p false) q) (get (child p true) q)
    | _, .duplication => return singleCosts g b (get p (child q false)) (get p (child q true))
    | _, _ => return (⊤, ⊤)
  entry (t : List (PairLabel × Costs)) (x y : GeneAddress) : Costs := (t.lookup (x, y)).getD (⊤, ⊤)

/-- The two gene families have species tree `(s,(t,(u,v)))`, with two nested duplications
in each family's `s` branch and no losses. Write the three `s` genes as `a,b,c` in family 0
and `p,q,r` in family 1, in leaf order. The non-singleton linear chromosomes are `a p b r`
and `c q` in `s` and the pair of family representatives in `v`; all genes in `t,u` are on
singleton chromosomes. Thus all five observed adjacencies lie between the same two families,
whose roots are in the same species and span the observed extremities in each tree.

Sources: Example derived here for the input and equivalence relation of Bérard et al. (2012),
§§2 and 4.1, doi:10.1093/bioinformatics/bts374. -/
def crossingData : GeneData :=
  let e := GeneTree.extant
  let d := GeneTree.duplication (.duplication e e) e
  let family := GeneTree.speciation d (.speciation e (.speciation e e))
  let pair (p q : List Bool) : PairLabel := (⟨0, p⟩, ⟨1, q⟩)
  let s := BinaryTree.node () .nil (.node () .nil (.node () .nil .nil))
  let a := [false, false, false]
  let b := [false, false, true]
  let c := [false, true]
  let v := [true, true, true]
  ⟨s, [([], family), ([], family)], [pair a a, pair b a, pair b c, pair c b,
    pair v v]⟩

/-- Three adjacency trees on `crossingData`. In `s`, let `X=((a,b),c)`, `A=(a,b)`,
`Y=((p,q),r)`, and `P=(p,q)`. The tree rooted at `(A,Y)` transmits `(a,p)` and `(b,r)`;
the tree rooted at `(X,P)` transmits `(b,p)` and `(c,q)`. Both use a joint duplication
followed by one single duplication. The third tree consists of the observation in `v`.

Sources: Witness derived here for the adjacency-tree rules of Bérard et al. (2012), §2,
doi:10.1093/bioinformatics/bts374. -/
def crossingForest : List AdjacencyTree :=
  let pair (p q : List Bool) : PairLabel := (⟨0, p⟩, ⟨1, q⟩)
  [⟨pair [false, false] [false], .joint false (.single true false .extant) .extant⟩,
   ⟨pair [false] [false, false], .joint false (.single false true .extant) .extant⟩,
   ⟨pair [true, true, true] [true, true, true], .extant⟩]

set_option maxRecDepth 8192 in
/-- **Counterexample to optimality for unordered adjacency forests.** For `crossingData`,
with both gain and break cost one, the gene trees are reconciled and the printed recurrence
at their two roots gives `(c₀,c₁)=(4,4)`. In contrast, `crossingForest` is admissible and
has cost three, strictly below the smaller root value. There is no assumption that different
adjacency trees choose a common temporal order for duplications.

Sources: Counterexample derived here to the unrestricted combination of §2 and §4.2,
Theorem 1 and Case 6 of Bérard et al. (2012), doi:10.1093/bioinformatics/bts374. -/
theorem crossingForest_counterexample :
    crossingData.reconciled = true ∧
    decoCosts crossingData 1 1 ⟨0, []⟩ ⟨1, []⟩ = (4, 4) ∧
    forestCost? crossingData 1 1 crossingForest = some 3 ∧
    (3 : ℕ∞) < min (decoCosts crossingData 1 1 ⟨0, []⟩ ⟨1, []⟩).1
      (decoCosts crossingData 1 1 ⟨0, []⟩ ⟨1, []⟩).2 := by
  have h : decoCosts crossingData 1 1 ⟨0, []⟩ ⟨1, []⟩ = (4, 4) := by decide +kernel
  refine ⟨by decide, h, by decide, ?_⟩
  rw [h]
  decide

end Phylogenetics.AdjacencyForest
