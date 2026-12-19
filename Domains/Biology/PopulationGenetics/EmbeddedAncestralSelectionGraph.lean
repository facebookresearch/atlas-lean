/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.MutationSelectionInteraction
public import MathlibExt.Dynamics.EquilibriumStability
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Data.Finset.Powerset
import Mathlib.Probability.Martingale.Basic

/-!
# The embedded ancestral selection graph of the mutation–selection equation with interaction

Baake, Cordero and Hummel (2022) trace a sampled individual of the Moran model with mutation,
selection and pairwise interaction backwards in time. In the large population limit this gives the
**embedded ancestral selection graph** (eASG): a random tree whose leaves branch in two at rate
`s` (a selective event: a continuing line and an incoming line), in three at rate `γ` (an
interactive event: a continuing line, a checking line and an incoming line), and are marked by a
beneficial mutation `∘` at rate `u ν₀` or a deleterious mutation `×` at rate `u ν₁`, each leaf
independently. Given types at the leaves, the type of the root propagates down the tree: a mark
`×` (`∘`) forces the unfit type `1` (the fit type `0`); at a binary branching the vertex is unfit
iff both children are; at a ternary branching it is unfit iff the continuing (left) child is unfit
and at least one of the checking (middle) and incoming (right) children is unfit.

## Main definitions

* `Xi`: the ordered rooted trees `Ξ` of the source: leaves, vertices of outdegree `1` marked
  `×` or `∘`, binary and ternary vertices.
* `Xi.leaves`: the leaves of a tree, as paths from the root.
* `Xi.rootType α c`: the type of the root of `α` under the leaf-type configuration `c`
  (Definition 2.8); `Xi.ancType α c` the ancestral type of the root (Definition 2.29).
* `Xi.H α z`, `Xi.Hstar α z`: the probability that the root has the unfit type, resp. that its
  ancestral type is unfit, when the leaf types are i.i.d. Bernoulli with parameter `z`.
* `IsUnstableInteriorEquilibrium s γ u ν₀ y₀`: `y₀` is an equilibrium in `(0, 1)` of the
  mutation–selection equation that is not Lyapunov stable.
* `easgGenerator s γ u ν₀ φ α`: the generator of the eASG process (Definition 2.9).
* `IsEASGProcess s γ u ν₀ P a`: `a` is the eASG process, through its martingale problem.
* `WTree`, `Xi.strat`, `Ups.H`: the weighted tripod trees `Υ`, the stratification map
  `s : Ξ^✂ → Υ_Δ` (Definition 2.20) and the probability `ℋ` of the output type being `1`
  (Definition 2.21); the sASG process is `s(ā_t)` for the pASG process `ā`.
* `IsPruned`, `Xi.unmarkedLeaves`, `Xi.piCross`, `Xi.piCirc`, `pasgGenerator`,
  `IsPASGProcess s γ u ν₀ P a`: the pruned trees `Ξ^✂` (marks on leaves only), the pruning
  operations `π^×_ℓ` and `π^∘_ℓ` (Definition 2.16), and the pruned ASG process.

## Modelling choices

* Vertices are identified with their paths from the root, so that a leaf-type configuration is a
  function of the paths of the leaves, `Config = List Dir → Bool`, and `H` is the sum over the
  subsets `S` of the leaves of the unfit leaves, weighted by `z^{|S|} (1 - z)^{|L| - |S|}`.
* The eASG process is the continuous-time Markov chain with the rates of Definition 2.9 on the
  countable set of trees; it is non-explosive (the number of leaves grows like a Yule process).
  It is given by the martingale problem of its generator for the finitely supported test
  functions, on any probability space, with càdlàg paths for the discrete topology (for the eASG
  the generator of a finitely supported function is bounded; for the pASG it is not, since many
  trees are pruned to the same small tree, and the integrability of the martingale is part of the
  condition).
* The rates `s`, `γ`, `u` are nonnegative and `u > 0`, as in the source; the stochastic
  representation of the equilibria fails for `s = γ = u = 0`, where the process is constant.
* The marks `×` and `∘` are the Booleans `true` and `false` of `Xi.mark`: `true` is the
  deleterious mutation `×` (to the unfit type `1`) and `false` the beneficial mutation `∘`.

## References

* E. Baake, F. Cordero and S. Hummel, *Lines of descent in the deterministic mutation–selection
  model with pairwise interaction*, Ann. Appl. Probab. 32 (2022), 2400–2447,
  <https://doi.org/10.1214/21-AAP1736>; read as the preprint arXiv:1812.00872v3, whose numbering is
  used: Section 2.4, Definitions 2.8, 2.9 and 2.29; the published text was not checked.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.EmbeddedAncestralSelectionGraph

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-- The three directions to the children of a vertex: the **left** (continuing), **middle**
(checking) and **right** (incoming) child. A vertex of outdegree `1` has only a middle child. -/
inductive Dir
  | left
  | mid
  | right
  deriving DecidableEq

/-- The ordered rooted trees `Ξ` of the source: a leaf; a vertex of outdegree `1` marked `×`
(`true`) or `∘` (`false`) with its single (middle) child; a binary vertex with a left and a right
child; a ternary vertex with a left, a middle and a right child.

Source: Baake, Cordero and Hummel (2022), Section 2.4. -/
inductive Xi
  | leaf : Xi
  | mark : Bool → Xi → Xi
  | bin : Xi → Xi → Xi
  | ter : Xi → Xi → Xi → Xi
  deriving DecidableEq

open Xi Dir

/-- Every set of trees is measurable. -/
instance : MeasurableSpace Xi := ⊤

/-- The discrete topology on the trees (for the càdlàg paths of the eASG process). -/
instance : TopologicalSpace Xi := ⊥

/-- A **leaf-type configuration**: the type (`true` for the unfit type `1`, `false` for the fit
type `0`) of the vertex at each path from the root. Only the values at the paths of the leaves
matter. -/
abbrev Config := List Dir → Bool

/-- The configuration seen from the child in the direction `d`. -/
def Config.shift (d : Dir) (c : Config) : Config := fun p => c (d :: p)

/-- The **leaves** of a tree, as paths from the root. -/
def Xi.leaves : Xi → Finset (List Dir)
  | leaf => {[]}
  | mark _ t => t.leaves.image (List.cons mid)
  | bin l r => l.leaves.image (List.cons left) ∪ r.leaves.image (List.cons right)
  | ter l m r => l.leaves.image (List.cons left) ∪ m.leaves.image (List.cons mid) ∪
      r.leaves.image (List.cons right)

/-- The **type of the root** of a tree under the leaf-type configuration `c` (type propagation,
Definition 2.8): `true` for the unfit type `1`. At a ternary vertex the type is unfit iff the left
child is unfit and at least one of the middle and right children is. (Definition 2.8 (4) as
printed in the preprint reads "`c_left = 1` and `c_left + c_right > 0`", where the middle child
does not occur: a misprint. The rule used here is the intended one, as in the page and as in the
ancestral leaf of Definition 2.29.)

Source: Baake, Cordero and Hummel (2022), Definition 2.8. -/
def Xi.rootType : Xi → Config → Bool
  | leaf, c => c []
  | mark b _, _ => b
  | bin l r, c => l.rootType (c.shift left) && r.rootType (c.shift right)
  | ter l m r, c => l.rootType (c.shift left) &&
      (m.rootType (c.shift mid) || r.rootType (c.shift right))

/-- The **ancestral type** of the root of a tree under the leaf-type configuration `c`
(Definition 2.29): the type of the ancestral leaf of the root, found by following, at each
binary vertex, the incoming (right) child if it has the fit type and the continuing (left) child
otherwise, and at each ternary vertex the incoming child if the checking and the incoming
children both have the fit type and the continuing child otherwise.

Source: Baake, Cordero and Hummel (2022), Definition 2.29. -/
def Xi.ancType : Xi → Config → Bool
  | leaf, c => c []
  | mark _ t, c => t.ancType (c.shift mid)
  | bin l r, c =>
      if r.rootType (c.shift right) = false then r.ancType (c.shift right)
      else l.ancType (c.shift left)
  | ter l m r, c =>
      if m.rootType (c.shift mid) = false ∧ r.rootType (c.shift right) = false then
        r.ancType (c.shift right)
      else l.ancType (c.shift left)

/-- The configuration in which exactly the leaves in `S` have the unfit type. -/
def Config.ofSet (S : Finset (List Dir)) : Config := fun p => decide (p ∈ S)

/-- `H(α, z)`: the probability that the root of `α` has the unfit type when the types of the
leaves are i.i.d. Bernoulli with parameter `z` (the probability of the unfit type).

Source: Baake, Cordero and Hummel (2022), Section 2.4. -/
noncomputable def Xi.H (α : Xi) (z : ℝ) : ℝ :=
  ∑ S ∈ α.leaves.powerset, (if α.rootType (Config.ofSet S) then 1 else 0) *
    (z ^ S.card * (1 - z) ^ (α.leaves.card - S.card))

/-- `H⋆(α, z)`: the probability that the ancestral type of the root of `α` is the unfit type when
the types of the leaves are i.i.d. Bernoulli with parameter `z`.

Source: Baake, Cordero and Hummel (2022), Section 2.8. -/
noncomputable def Xi.Hstar (α : Xi) (z : ℝ) : ℝ :=
  ∑ S ∈ α.leaves.powerset, (if α.ancType (Config.ofSet S) then 1 else 0) *
    (z ^ S.card * (1 - z) ^ (α.leaves.card - S.card))

/-- `y₀` is an **unstable equilibrium in `(0, 1)`** of the mutation–selection equation with
pairwise interaction: an equilibrium in `(0, 1)` that is not Lyapunov stable for the solutions
starting in `[0, 1]`. -/
def IsUnstableInteriorEquilibrium (s γ u ν₀ y₀ : ℝ) : Prop :=
  y₀ ∈ Ioo 0 1 ∧ MutationSelectionInteraction.field s γ u ν₀ y₀ = 0 ∧
    ¬ MathlibExt.Dynamics.EquilibriumStability.IsLyapunovStable
      (MutationSelectionInteraction.IsSolution s γ u ν₀) y₀ (Icc 0 1)

/-- The tree `α` with the leaf at the path `p` replaced by the tree `t`: if `p` is not the path of
a leaf, `α` is unchanged. -/
def Xi.graft : Xi → List Dir → Xi → Xi
  | leaf, [], t => t
  | leaf, _ :: _, _ => leaf
  | mark b c, [], _ => mark b c
  | mark b c, d :: p, t => if d = mid then mark b (c.graft p t) else mark b c
  | bin l r, [], _ => bin l r
  | bin l r, d :: p, t =>
      match d with
      | left => bin (l.graft p t) r
      | right => bin l (r.graft p t)
      | mid => bin l r
  | ter l m r, [], _ => ter l m r
  | ter l m r, d :: p, t =>
      match d with
      | left => ter (l.graft p t) m r
      | mid => ter l (m.graft p t) r
      | right => ter l m (r.graft p t)

/-- The **generator** of the eASG process (Definition 2.9) on a function `φ` of the trees: at each
leaf, a binary branching at rate `s`, a ternary branching at rate `γ`, a deleterious mutation `×`
at rate `u ν₁` and a beneficial mutation `∘` at rate `u ν₀`, with `ν₁ = 1 - ν₀`.

Source: Baake, Cordero and Hummel (2022), Definition 2.9. -/
noncomputable def easgGenerator (s γ u ν₀ : ℝ) (φ : Xi → ℝ) (α : Xi) : ℝ :=
  ∑ p ∈ α.leaves,
    (s * (φ (α.graft p (bin leaf leaf)) - φ α) +
      γ * (φ (α.graft p (ter leaf leaf leaf)) - φ α) +
      u * (1 - ν₀) * (φ (α.graft p (mark true leaf)) - φ α) +
      u * ν₀ * (φ (α.graft p (mark false leaf)) - φ α))

/-- The **natural σ-algebra** of the process `X` up to the time `s`. -/
abbrev pastSigma {Ω S : Type*} [MeasurableSpace S] (X : ℝ≥0 → Ω → S)
    (s : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ u ∈ Iic s, MeasurableSpace.comap (X u) inferInstance

/-- `Y` is a **martingale** on `(Ω, P)` for the natural filtration of the process `X`. -/
def IsMartingaleOf {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] (P : Measure Ω)
    (X : ℝ≥0 → Ω → S) (Y : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ t, Integrable (Y t) P) ∧
    ∀ s t : ℝ≥0, s ≤ t → ∀ A : Set Ω, MeasurableSet[pastSigma X s] A →
      ∫ w in A, Y t w ∂P = ∫ w in A, Y s w ∂P

/-- The time integral `∫₀ᵗ g(u) du` of a function of the time in `ℝ≥0`. -/
noncomputable def timeIntegral (g : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ u in (0 : ℝ)..t, g u.toNNReal

/-- `a` is the **eASG process** on `(Ω, P)`: a process with càdlàg paths in the trees such that
`φ(a_t) - ∫₀ᵗ (ℒφ)(a_u) du` is a martingale for the natural filtration of `a`, for every finitely
supported test function `φ` (the generator `ℒ = easgGenerator s γ u ν₀`; for these test functions
`ℒφ` is bounded).

Source: Baake, Cordero and Hummel (2022), Definition 2.9. -/
structure IsEASGProcess {Ω : Type*} [MeasurableSpace Ω] (s γ u ν₀ : ℝ) (P : Measure Ω)
    (a : ℝ≥0 → Ω → Xi) : Prop where
  /-- Each `a t` is measurable. -/
  measurable : ∀ t, Measurable (a t)
  /-- The paths are `càdlàg`. -/
  cadlag : ∀ w, IsCadlag fun t => a t w
  /-- The martingale problem of the generator, for the finitely supported test functions. -/
  martingale : ∀ φ : Xi → ℝ, (Function.support φ).Finite →
    IsMartingaleOf P a fun t w =>
      φ (a t w) - timeIntegral (fun v => easgGenerator s γ u ν₀ φ (a v w)) t


/-! ### The pruned ancestral selection graph -/

/-- The **unmarked leaves** `L̂` of a tree: the leaves that are not the child of a mark (in a pruned
tree the marks are carried by leaves, represented here by a mark vertex above a leaf). -/
def Xi.unmarkedLeaves : Xi → Finset (List Dir)
  | leaf => {[]}
  | mark _ _ => ∅
  | bin l r => l.unmarkedLeaves.image (List.cons left) ∪ r.unmarkedLeaves.image (List.cons right)
  | ter l m r => l.unmarkedLeaves.image (List.cons left) ∪ m.unmarkedLeaves.image (List.cons mid) ∪
      r.unmarkedLeaves.image (List.cons right)

/-- The **core pruned trees**: trees with vertices of outdegree `0`, `2` or `3`, in which a leaf can
carry a mark `×` (the mark vertex `mark true leaf`, with the leaf below) only as the left child of
a vertex of outdegree `3`. -/
inductive IsPrunedCore : Xi → Prop
  | leaf : IsPrunedCore leaf
  | bin {l r : Xi} : IsPrunedCore l → IsPrunedCore r → IsPrunedCore (bin l r)
  | ter {l m r : Xi} : IsPrunedCore l → IsPrunedCore m → IsPrunedCore r →
      IsPrunedCore (ter l m r)
  | terCross {m r : Xi} : IsPrunedCore m → IsPrunedCore r →
      IsPrunedCore (ter (mark true leaf) m r)

/-- The **pruned trees** `Ξ^✂`: the trees `×` (`mark true leaf`) and `∘` (`mark false leaf`) that
consist of a marked root, and the core pruned trees.

Source: Baake, Cordero and Hummel (2022), Section 2.5. -/
def IsPruned (α : Xi) : Prop :=
  α = mark true leaf ∨ α = mark false leaf ∨ IsPrunedCore α

/-- The subtree rooted at the vertex with the path `p`, if there is one. -/
def Xi.subAt : Xi → List Dir → Option Xi
  | α, [] => some α
  | leaf, _ :: _ => none
  | mark _ c, d :: p => if d = mid then c.subAt p else none
  | bin l r, d :: p =>
      match d with
      | left => l.subAt p
      | right => r.subAt p
      | mid => none
  | ter l m r, d :: p =>
      match d with
      | left => l.subAt p
      | mid => m.subAt p
      | right => r.subAt p

/-- The tree with the subtree rooted at the vertex with the path `p` replaced by `t`; unchanged if
there is no such vertex. -/
def Xi.replaceAt : Xi → List Dir → Xi → Xi
  | _, [], t => t
  | leaf, _ :: _, _ => leaf
  | mark b c, d :: p, t => if d = mid then mark b (c.replaceAt p t) else mark b c
  | bin l r, d :: p, t =>
      match d with
      | left => bin (l.replaceAt p t) r
      | right => bin l (r.replaceAt p t)
      | mid => bin l r
  | ter l m r, d :: p, t =>
      match d with
      | left => ter (l.replaceAt p t) m r
      | mid => ter l (m.replaceAt p t) r
      | right => ter l m (r.replaceAt p t)

/-- The child of a vertex in the direction `d`, with the flag "this child is the left child of a
vertex of outdegree `3`". -/
def Xi.child : Xi → Dir → Option (Xi × Bool)
  | leaf, _ => none
  | mark _ c, d => if d = mid then some (c, false) else none
  | bin l r, d =>
      match d with
      | left => some (l, false)
      | right => some (r, false)
      | mid => none
  | ter l m r, d =>
      match d with
      | left => some (l, true)
      | mid => some (m, false)
      | right => some (r, false)

/-- A vertex is a **firewall** (Definition 2.15) if it is the root or the left child of a vertex of
outdegree `3` (the flag), or has outdegree `2`, or has outdegree `3` and an unmarked left child.

Source: Baake, Cordero and Hummel (2022), Definition 2.15. -/
def Xi.isFirewall (α : Xi) (flag : Bool) : Bool :=
  flag || (match α with
    | bin _ _ => true
    | ter (mark _ _) _ _ => false
    | ter _ _ _ => true
    | _ => false)

/-- Whether the vertex at the path `p` is the root or the left child of a vertex of outdegree `3`
(the flag of the endpoint of the path, the flag of the root being `flag`). -/
def Xi.endFlag : Xi → Bool → List Dir → Bool
  | _, flag, [] => flag
  | α, _, d :: p =>
      match α.child d with
      | some (c, cflag) => c.endFlag cflag p
      | none => false

/-- The depth of the most recent firewall strictly above the vertex at the path `p` (the flag of the
root being `flag`), if there is one. -/
def Xi.strictFirewall : Xi → Bool → List Dir → Option ℕ
  | _, _, [] => none
  | α, flag, d :: p =>
      match α.child d with
      | some (c, cflag) =>
          match c.strictFirewall cflag p with
          | some k => some (k + 1)
          | none => if α.isFirewall flag then some 0 else none
      | none => if α.isFirewall flag then some 0 else none

/-- The depth of the root of the region (Definition 2.14) of the vertex at the path `p`, that is of
its most recent ancestor that is the middle or right child of a vertex of outdegree `3`; `none` when
the region of the vertex contains the root of the tree. -/
def Xi.regionRootDepth : Xi → List Dir → Option ℕ
  | _, [] => none
  | α, d :: p =>
      match α.child d with
      | some (c, _) =>
          match c.regionRootDepth p with
          | some k => some (k + 1)
          | none =>
              match α, d with
              | ter _ _ _, mid => some 1
              | ter _ _ _, right => some 1
              | _, _ => none
      | none => none

/-- The pruning operation `π^×_ℓ` (Definition 2.16) at the leaf with the path `p`: a firewall leaf
is marked `×`; otherwise the subtree rooted in the most recent firewall `w` above it is replaced
by the subtree rooted in the child of `w` that is not on the path to the leaf if `w` has outdegree
`2`, and by the subtree rooted in the left child of `w` if `w` has outdegree `3`.

Source: Baake, Cordero and Hummel (2022), Definition 2.16 (1a), (1b). -/
def Xi.piCross (α : Xi) (p : List Dir) : Xi :=
  if α.endFlag true p then α.replaceAt p (mark true leaf)
  else
    match α.strictFirewall true p with
    | none => α
    | some k =>
        match α.subAt (p.take k), p[k]? with
        | some (bin l r), some d => α.replaceAt (p.take k) (if d = left then r else l)
        | some (ter l _ _), some _ => α.replaceAt (p.take k) l
        | _, _ => α

/-- The pruning operation `π^∘_ℓ` (Definition 2.16) at the leaf with the path `p`: if the region of
the leaf contains the root the result is `∘`; otherwise the subtree rooted in the root `ρ` of the
region is removed, so that its parent `v` of outdegree `3` becomes a vertex of outdegree `2` with
its remaining children (the left child and the other of the middle and right children), and if the
left child of `v` has a mark, `π^×` is applied to it.

Source: Baake, Cordero and Hummel (2022), Definition 2.16 (2a), (2b). -/
def Xi.piCirc (α : Xi) (p : List Dir) : Xi :=
  match α.regionRootDepth p with
  | none => mark false leaf
  | some k =>
      match α.subAt (p.take (k - 1)), p[k - 1]? with
      | some (ter l m r), some e =>
          let α' := α.replaceAt (p.take (k - 1)) (if e = mid then bin l r else bin l m)
          match l with
          | mark _ _ => α'.piCross (p.take (k - 1) ++ [left])
          | _ => α'
      | _, _ => α

/-- The **generator** of the pASG process on the pruned trees: at each unmarked leaf `ℓ`, a binary
branching at rate `s`, a ternary branching at rate `γ`, the pruning `π^×_ℓ` at rate `u ν₁` and the
pruning `π^∘_ℓ` at rate `u ν₀`, with `ν₁ = 1 - ν₀`.

Source: Baake, Cordero and Hummel (2022), Section 2.5. -/
noncomputable def pasgGenerator (s γ u ν₀ : ℝ) (φ : Xi → ℝ) (α : Xi) : ℝ :=
  ∑ p ∈ α.unmarkedLeaves,
    (s * (φ (α.graft p (bin leaf leaf)) - φ α) +
      γ * (φ (α.graft p (ter leaf leaf leaf)) - φ α) +
      u * (1 - ν₀) * (φ (α.piCross p) - φ α) +
      u * ν₀ * (φ (α.piCirc p) - φ α))

/-- `ā` is the **pASG process** on `(Ω, P)`: a process with càdlàg paths in the pruned trees such
that `φ(ā_t) - ∫₀ᵗ (ℒφ)(ā_u) du` is a martingale for the natural filtration of `ā`, for every
finitely supported test function `φ` (the generator `ℒ = pasgGenerator s γ u ν₀`). The states `×`
and `∘` are absorbing: they have no unmarked leaf.

Source: Baake, Cordero and Hummel (2022), Section 2.5. -/
structure IsPASGProcess {Ω : Type*} [MeasurableSpace Ω] (s γ u ν₀ : ℝ) (P : Measure Ω)
    (a : ℝ≥0 → Ω → Xi) : Prop where
  /-- Each `a t` is measurable. -/
  measurable : ∀ t, Measurable (a t)
  /-- The values are pruned trees. -/
  pruned : ∀ t, ∀ᵐ w ∂P, IsPruned (a t w)
  /-- The paths are `càdlàg`. -/
  cadlag : ∀ w, IsCadlag fun t => a t w
  /-- The martingale problem of the generator, for the finitely supported test functions. -/
  martingale : ∀ φ : Xi → ℝ, (Function.support φ).Finite →
    IsMartingaleOf P a fun t w =>
      φ (a t w) - timeIntegral (fun v => pasgGenerator s γ u ν₀ φ (a v w)) t


/-! ### The stratified ancestral selection graph -/

mutual
/-- The **weighted tripod trees** `Υ`: a primary vertex (a region of a pruned tree) with its weight
`m(v)`, the number of its unmarked leaves, and the list of its secondary vertices (the vertices of
outdegree `3` of the region), each with its two primary children (the regions of the middle and
right children). The children of a vertex are unordered in the source; here they are listed, and
nothing depends on the order.

Source: Baake, Cordero and Hummel (2022), Definition 2.19. -/
inductive WTree : Type
  | node : ℕ → Kids → WTree

/-- The list of the secondary vertices of a primary vertex, each with its two primary children. -/
inductive Kids : Type
  | nil : Kids
  | cons : WTree → WTree → Kids → Kids
end

/-- The concatenation of two lists of secondary vertices. -/
def Kids.append : Kids → Kids → Kids
  | Kids.nil, k => k
  | Kids.cons a b rest, k => Kids.cons a b (rest.append k)

/-- The weight of the root region of a tree and the list of the secondary vertices of the root
region: the root region of a vertex contains its left child (and the child of a mark and both
children of a binary vertex), and a ternary vertex contributes a secondary vertex, whose two
children are the regions rooted in its middle and right children. -/
def Xi.regionData : Xi → ℕ × Kids
  | leaf => (1, Kids.nil)
  | mark _ _ => (0, Kids.nil)
  | bin l r => ((l.regionData).1 + (r.regionData).1, (l.regionData).2.append (r.regionData).2)
  | ter l m r => ((l.regionData).1,
      (l.regionData).2.append (Kids.cons (WTree.node (m.regionData).1 (m.regionData).2)
        (WTree.node (r.regionData).1 (r.regionData).2) Kids.nil))

/-- The **stratification** `s` (Definition 2.20): `Δ` (`none`) for the tree `∘`, and otherwise the
weighted tripod tree whose primary vertices are the regions of the tree, weighted by their number
of unmarked leaves, and whose secondary vertices are the vertices of outdegree `3`.

Source: Baake, Cordero and Hummel (2022), Definition 2.20. -/
def Xi.strat (α : Xi) : Option WTree :=
  if α = mark false leaf then none else some (WTree.node (α.regionData).1 (α.regionData).2)

mutual
/-- `ℋ(𝒯, z)` (Definition 2.21): the probability that the output type of the weighted tripod tree
`𝒯` is `1` when its primary vertices `v` independently have the type `1` with probability
`z^{m(v)}`: `z^{m(root)}` times, for each secondary vertex of the root, the probability that the
maximum of the output types of its two children is `1`. -/
noncomputable def WTree.H : WTree → ℝ → ℝ
  | WTree.node m ks, z => z ^ m * ks.H z

/-- The product over the secondary vertices of the probability that the maximum of the output types
of its two children is `1`. -/
noncomputable def Kids.H : Kids → ℝ → ℝ
  | Kids.nil, _ => 1
  | Kids.cons a b rest, z => (1 - (1 - a.H z) * (1 - b.H z)) * rest.H z
end

/-- `ℋ` on `Υ_Δ = Υ ∪ {Δ}`: `ℋ(Δ, z) = 0`. -/
noncomputable def Ups.H : Option WTree → ℝ → ℝ
  | none, _ => 0
  | some T, z => T.H z

/-- The weighted tripod tree `{0}`: a root of weight `0` without secondary vertices. -/
def WTree.zero : WTree := WTree.node 0 Kids.nil

end Domains.Biology.PopulationGenetics.EmbeddedAncestralSelectionGraph
