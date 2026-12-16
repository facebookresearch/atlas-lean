/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Logic.Relation

/-!
# Formal Hierarchical Event Descriptor (HED) taxonomy schemas

The data of a HED schema: a finite is-a hierarchy given by parent-to-child specialization
edges and a root, globally unique short-form names, per-node validation attribute flags, and a
unit class for each value-taking node. A formal HED taxonomy schema is such data whose
hierarchy is acyclic, rooted and reachable from the root, with injective names; the standard
HED tree schema further gives every non-root node exactly one parent.

Sources: Robbins et al., *NeuroImage* 244 (2021), 118595, Section 2,
https://doi.org/10.1016/j.neuroimage.2021.118595; HED Specification v3.3.0, Sections 3.1.2,
3.1.3.1 and 3.2.1, and Section 8.2.
-/

@[expose] public section

universe u v

namespace InformationTheory.HED

/-- **HED schema attribute flags.** The schema attribute type has exactly the six constructors
`takesValue`, `extensionAllowed`, `unique`, `requireChild`, `reserved`, and
`topLevelTagGroup`. -/
inductive SchemaAttribute
  | takesValue
  | extensionAllowed
  | unique
  | requireChild
  | reserved
  | topLevelTagGroup
  deriving DecidableEq

/-- **HED taxonomy data.** Taxonomy data is a tuple of specialization edges, a root,
short-form names, node attribute sets, and unit classes assigned exactly to value-taking
nodes. -/
structure TaxonomyData (V : Type u) (U : Type v) where
  /-- `edge p c` means that `c` specializes `p`; reversing it gives the `is-a` relation. -/
  edge : V → V → Prop
  /-- The distinguished root is a vertex of `V`. -/
  root : V
  /-- `shortName v` is the short-form name of vertex `v`. -/
  shortName : V → String
  /-- `attributes v` is the set of schema attribute flags assigned to vertex `v`. -/
  attributes : V → Set SchemaAttribute
  /-- `unit v` assigns a unit class to each vertex carrying `takesValue`. -/
  unit : {v : V // SchemaAttribute.takesValue ∈ attributes v} → U

/-- **Formal Hierarchical Event Descriptor (HED) taxonomy schema.**
For finite vertex and unit-class types `V` and `U`, the formal HED taxonomy schemas are the
taxonomy data `S : TaxonomyData V U` satisfying absence of nonempty directed cycles, no
incoming edge at the root, reachability of every vertex from the root (allowing a path of
length zero), and injectivity of the short-form names. The data consists of parent-to-child
specialization edges, a root, short-form names, attribute sets, and a unit-class assignment on
exactly the nodes carrying `takesValue`. The inverse edge relation is the `is-a` relation. The
six attribute flags are precisely the constructors of `SchemaAttribute`, and names are
represented by `String`. With `standardTree = false` these are the general taxonomy
conditions; with `standardTree = true`, every non-root vertex additionally has exactly one
parent, giving the standard HED tree schema.

Sources: Robbins et al., *NeuroImage* 244 (2021), 118595, Section 2,
https://doi.org/10.1016/j.neuroimage.2021.118595;
Bigdely-Shamlo et al., *Frontiers in Neuroinformatics* 10 (2016), 14,
https://doi.org/10.3389/fninf.2016.00014;
HED Specification v3.3.0, Sections 3.1.2, 3.1.3.1 and 3.2.1,
https://github.com/hed-standard/hed-specification/blob/v3.3.0/docs/source/03_HED_formats.md,
and Section 8.2,
https://github.com/hed-standard/hed-specification/blob/v3.3.0/docs/source/08_HED_ontology.md,
matching standard schema 8.3.0. -/
def formalHEDTaxonomySchema (V : Type u) [Finite V] (U : Type v) [Finite U]
    (standardTree : Bool) : Type (max u v) :=
  {S : TaxonomyData V U //
    (∀ v : V, ¬ Relation.TransGen S.edge v v) ∧
    (∀ p : V, ¬ S.edge p S.root) ∧
    (∀ v : V, Relation.ReflTransGen S.edge S.root v) ∧
    Function.Injective S.shortName ∧
    (standardTree = true → ∀ v : V, v ≠ S.root → ∃! p : V, S.edge p v)}

end InformationTheory.HED
