/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Semantics.LTS.Relation
public import Mathlib.Data.Finset.SDiff

/-!
# Take–grant protection graphs

The graph stores an active finite subset of an ambient vertex type. Its subjects are a subset of
that carrier, and the remaining vertices are objects. In particular, an edge may originate at an
object, as when a Grant gives rights to an object. The ambient type need not be finite; Create
requires an unused vertex name in it. The rights alphabet is finite and includes distinct read,
write, take and grant rights; it can also contain other rights.

Each ordered pair has one label, with the empty label representing absence of an edge. Take and
Grant transfer a subset of the rights of an existing edge, using union on the receiving edge.
They do not consume the copied rights. Take, Grant and Remove require their indicated source
edge to exist even when the set of rights to transfer or remove is empty. Creating a vertex
with an empty label adds an isolated vertex, and removing every right on an edge deletes it.

`deJure` labels each step by the rule and its operands. `Reachable` interprets `G ⊢* H` as
`Relation.ReflTransGen (deJure right).UnlabelledTr G H`, allowing zero steps. The theorem
`reachable_iff_canReach` identifies this with `LTS.CanReach` for the same system.
Implicit edges, de facto rules and the can-share and can-know predicates are not included.

## References

* Matt Bishop, “Conspiracy and Information Flow in the Take-Grant Protection Model”,
  *Journal of Computer Security* 4(4):331–359, 1996, §2, the protection graph and the
  take, grant, create and remove rules (author copy, pp. 2–3). For finite de jure reachability,
  see the definition of can-share in §2 (author copy, p. 4).
  <https://nob.cs.ucdavis.edu/bishop/papers/1996-jcs/tgconsp.pdf>
-/

@[expose] public section

namespace Cslib.Security.AccessControl.TakeGrant

/-- **Distinguished rights.** The four names interpreted by an embedding into the rights alphabet
of a protection graph. -/
inductive BasicRight where
  | read | write | take | grant
  deriving DecidableEq

/-- **Take–grant protection graph.** A finite carrier of vertices in `V` and a subset of subjects;
all other carrier vertices are objects. An embedding `right` designates the four distinct basic
rights in the finite alphabet `R`. Each ordered pair of vertices has one finite set of rights as
its label, empty exactly when there is no edge. Pairs with an endpoint outside the carrier must
have empty labels. See Matt Bishop, “Conspiracy and Information Flow in the Take-Grant Protection
Model”, §2 (author copy, p. 2). -/
@[ext]
structure ProtectionGraph (V : Type*) {R : Type*} [Finite R] (right : BasicRight ↪ R) where
  /-- The finite carrier of the graph. -/
  vertices : Finset V
  /-- The subject vertices in the carrier. -/
  subjects : Finset V
  /-- Every subject is in the carrier. -/
  subjects_subset_vertices : subjects ⊆ vertices
  /-- The rights on an ordered pair, with an empty label denoting no edge. -/
  label : V → V → Finset R
  /-- A right on a pair of vertices requires both endpoints to be in the carrier. -/
  endpoints_of_mem_label {a b : V} {r : R} : r ∈ label a b → a ∈ vertices ∧ b ∈ vertices

namespace ProtectionGraph

variable {V R : Type*} [Finite R] {right : BasicRight ↪ R}
  {vertices subjects : Finset V} {label : V → V → Finset R}
  (hsubjects : subjects ⊆ vertices)
  (hendpoints : ∀ {a b : V} {r : R}, r ∈ label a b → a ∈ vertices ∧ b ∈ vertices)

/- The carrier projection of the public constructor. -/
theorem vertices_mk :
    (ProtectionGraph.mk (right := right) vertices subjects hsubjects label hendpoints).vertices =
      vertices := rfl

/- The subject projection of the public constructor. -/
theorem subjects_mk :
    (ProtectionGraph.mk (right := right) vertices subjects hsubjects label hendpoints).subjects =
      subjects := rfl

/- The edge-label projection of the public constructor. -/
theorem label_mk (a b : V) :
    (ProtectionGraph.mk (right := right) vertices subjects hsubjects label hendpoints).label a b =
      label a b := rfl

end ProtectionGraph

/-- **De jure rule instances.** The operands of a Take, Grant, Create or Remove, including the
rights to transfer, initialize or remove. Create records whether the new vertex is a subject.
The operands alone do not assert that the rule is applicable. -/
inductive Rule (V R : Type*) where
  | take (x y z : V) (rights : Finset R)
  | grant (x y z : V) (rights : Finset R)
  | create (x y : V) (asSubject : Bool) (rights : Finset R)
  | remove (x y : V) (rights : Finset R)

variable {V R : Type*} [Finite R] [DecidableEq V] [DecidableEq R] {right : BasicRight ↪ R}

/-- **De jure rewrites.** An instance of one of the following rules relates `G` to `H`.
* Take uses three distinct carrier vertices, with subject `x`, the take right on `x → y` and
  an existing `y → z` edge whose label contains `α`. It adds `α` to `x → z`.
* Grant uses three distinct carrier vertices, with subject `x`, the grant right on `x → y` and
  an existing `x → z` edge whose label contains `α`. It adds `α` to `y → z`.
* Create uses a subject `x` and a vertex name `y` outside the carrier. It inserts `y` into the
  carrier and also into the subjects if requested, setting the label on `x → y` to `α`.
* Remove uses distinct carrier vertices, with subject `x` and an existing `x → y` edge.
  It subtracts `α` from the label on `x → y`, whether or not all rights in `α` were present.

Take and Grant use label union, including when the target label or `α` is empty. Remove deletes
an edge exactly when its resulting label is empty. In each rule only the indicated label is
updated, and only Create changes the carrier or subjects. Labels outside the carrier are empty
by `ProtectionGraph`. See Matt Bishop, “Conspiracy and Information Flow in the Take-Grant
Protection Model”, §2, take, grant, create and remove (author copy, pp. 2–3). -/
inductive Rule.Yields : Rule V R → ProtectionGraph V right → ProtectionGraph V right → Prop where
  | take {x y z : V} {α : Finset R} {G H : ProtectionGraph V right}
      (hx : x ∈ G.subjects) (hy : y ∈ G.vertices) (hz : z ∈ G.vertices)
      (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (ht : right .take ∈ G.label x y) (hsource : (G.label y z).Nonempty)
      (hsub : α ⊆ G.label y z)
      (hvertices : H.vertices = G.vertices) (hsubjects : H.subjects = G.subjects)
      (hlabel : ∀ a b, H.label a b =
        if (a, b) = (x, z) then G.label x z ∪ α else G.label a b) :
      Yields (.take x y z α) G H
  | grant {x y z : V} {α : Finset R} {G H : ProtectionGraph V right}
      (hx : x ∈ G.subjects) (hy : y ∈ G.vertices) (hz : z ∈ G.vertices)
      (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (hg : right .grant ∈ G.label x y) (hsource : (G.label x z).Nonempty)
      (hsub : α ⊆ G.label x z)
      (hvertices : H.vertices = G.vertices) (hsubjects : H.subjects = G.subjects)
      (hlabel : ∀ a b, H.label a b =
        if (a, b) = (y, z) then G.label y z ∪ α else G.label a b) :
      Yields (.grant x y z α) G H
  | create {x y : V} {asSubject : Bool} {α : Finset R} {G H : ProtectionGraph V right}
      (hx : x ∈ G.subjects) (hfresh : y ∉ G.vertices)
      (hvertices : H.vertices = insert y G.vertices)
      (hsubjects : H.subjects = if asSubject then insert y G.subjects else G.subjects)
      (hlabel : ∀ a b, H.label a b = if (a, b) = (x, y) then α else G.label a b) :
      Yields (.create x y asSubject α) G H
  | remove {x y : V} {α : Finset R} {G H : ProtectionGraph V right}
      (hx : x ∈ G.subjects) (hy : y ∈ G.vertices) (hxy : x ≠ y)
      (hsource : (G.label x y).Nonempty)
      (hvertices : H.vertices = G.vertices) (hsubjects : H.subjects = G.subjects)
      (hlabel : ∀ a b, H.label a b =
        if (a, b) = (x, y) then G.label x y \ α else G.label a b) :
      Yields (.remove x y α) G H

/-- **De jure transition system.** A labelled transition of this system is a single
`Rule.Yields` rewrite on protection graphs for the fixed rights embedding `right`. -/
def deJure (right : BasicRight ↪ R) : LTS (ProtectionGraph V right) (Rule V R) where
  Tr G rule H := rule.Yields G H

/- The defining transition equation, for clients that do not unfold the system. -/
theorem deJure_tr_iff {rule : Rule V R} {G H : ProtectionGraph V right} :
    (deJure right).Tr G rule H ↔ rule.Yields G H := Iff.rfl

/-- **De jure reachability.** For graphs on the same vertex type and with the same fixed finite
rights alphabet and embedding, `Reachable G H` means that zero or more applications of the four
de jure rules take `G` to `H`, with the rule labels forgotten. This is `⊢*` in Matt Bishop,
“Conspiracy and Information Flow in the Take-Grant Protection Model”, §2, in the definition of
can-share (author copy, p. 4). -/
def Reachable (G H : ProtectionGraph V right) : Prop :=
  Relation.ReflTransGen (deJure right).UnlabelledTr G H

/-- **Reachability with a trace.** Two graphs over the same vertex type and finite rights alphabet
are de jure reachable exactly when the de jure transition system has a finite trace between them,
including the empty trace when the graphs coincide. -/
theorem reachable_iff_canReach {G H : ProtectionGraph V right} :
    Reachable G H ↔ (deJure right).CanReach G H :=
  LTS.reflTransGen_unlabelledTr_iff _

end Cslib.Security.AccessControl.TakeGrant
