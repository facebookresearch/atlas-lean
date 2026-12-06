/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Security.AccessControl.TakeGrant

namespace Cslib.Security.AccessControl.TakeGrant

/-- Specification of finite Take–grant protection graphs and their de jure rewrites.
`ProtectionGraph` supplies a finite active carrier, a subset of subjects, and one finite
rights label per ordered pair; the other vertices are objects. The finite rights alphabet
contains distinct read, write, take and grant rights through `right`. Empty labels represent
missing edges. The ambient vertex type need not be finite, so Create can use a fresh name.

The four cases give exactly the applicability guards and graph updates. Source edges for
Take, Grant and Remove must exist even when `α` is empty. Union copies rights, preserving
all other labels; empty initialization creates an isolated vertex, and set difference
removes an edge when its label becomes empty. Reachability is a finite list of rule
applications, including the empty list, equivalently the reflexive-transitive closure of
`Rule.Yields` with the rule label existentially quantified.

Source: Matt Bishop, “Conspiracy and Information Flow in the Take-Grant Protection Model”,
*Journal of Computer Security* 4(4):331–359, 1996, §2,
<http://nob.cs.ucdavis.edu/bishop/papers/1996-jcs/tgconsp.pdf>. -/
theorem_wanted deJure_specification {V R : Type*} [Finite R]
    [DecidableEq V] [DecidableEq R] (right : BasicRight ↪ R)
    (G H : ProtectionGraph V right) :
    (∀ rule : Rule V R, (deJure right).Tr G rule H ↔
      match rule with
      | .take x y z α =>
        x ∈ G.subjects ∧ y ∈ G.vertices ∧ z ∈ G.vertices ∧
        x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ right .take ∈ G.label x y ∧
        (G.label y z).Nonempty ∧ α ⊆ G.label y z ∧
        H.vertices = G.vertices ∧ H.subjects = G.subjects ∧
        ∀ a b, H.label a b =
          if (a, b) = (x, z) then G.label x z ∪ α else G.label a b
      | .grant x y z α =>
        x ∈ G.subjects ∧ y ∈ G.vertices ∧ z ∈ G.vertices ∧
        x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ right .grant ∈ G.label x y ∧
        (G.label x z).Nonempty ∧ α ⊆ G.label x z ∧
        H.vertices = G.vertices ∧ H.subjects = G.subjects ∧
        ∀ a b, H.label a b =
          if (a, b) = (y, z) then G.label y z ∪ α else G.label a b
      | .create x y asSubject α =>
        x ∈ G.subjects ∧ y ∉ G.vertices ∧ H.vertices = insert y G.vertices ∧
        H.subjects = (if asSubject then insert y G.subjects else G.subjects) ∧
        ∀ a b, H.label a b = if (a, b) = (x, y) then α else G.label a b
      | .remove x y α =>
        x ∈ G.subjects ∧ y ∈ G.vertices ∧ x ≠ y ∧ (G.label x y).Nonempty ∧
        H.vertices = G.vertices ∧ H.subjects = G.subjects ∧
        ∀ a b, H.label a b =
          if (a, b) = (x, y) then G.label x y \ α else G.label a b) ∧
    ((deJure right).CanReach G H ↔
      Relation.ReflTransGen
        (fun G₀ G₁ : ProtectionGraph V right => ∃ rule : Rule V R, rule.Yields G₀ G₁) G H)

end Cslib.Security.AccessControl.TakeGrant
