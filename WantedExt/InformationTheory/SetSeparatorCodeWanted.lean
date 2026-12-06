/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Disjoint
public import MathlibExt.InformationTheory.SetSeparatorCode

/-!
# Separating sets and set-separator codes
-/

@[expose] public section

namespace InformationTheory

open MathlibExt.InformationTheory

/-- The disjoint subset pairs on which a set-separator encoder is defined. -/
def DisjointSetPair (U : Type*) :=
  {p : Set U × Set U // Disjoint p.1 p.2}

/-- **Set-separator codes and their prefix-free refinement on a finite universe.**
The first predicate holds exactly when an encoder from disjoint subset pairs to finite binary
strings and a decoder from strings and universe elements to bits decode every pair to a
separating set. The second predicate holds exactly when the first holds and the encoder's
image is prefix-free. Different input pairs may have the same encoded string.

Sources: T. Li, J. Liang, H. Yu and R. Zhou, "Tight Cell-Probe Lower Bounds for Dynamic
Succinct Dictionaries", FOCS 2023; B. Chazelle, J. Kilian, R. Rubinfeld and A. Tal,
"The Bloomier Filter: An Efficient Data Structure for Static Support Lookup Tables",
SODA 2004. -/
def_wanted setSeparatorCodePredicates (U : Type*) [Finite U] :
    {predicates :
        ((DisjointSetPair U → List Bool) → (List Bool → U → Bool) → Prop) ×
        ((DisjointSetPair U → List Bool) → (List Bool → U → Bool) → Prop) //
      (∀ enc sep, predicates.1 enc sep ↔
        ∀ p : DisjointSetPair U,
          IsSeparatingSet p.val.1 p.val.2 {x : U | sep (enc p) x = true}) ∧
      (∀ enc sep, predicates.2 enc sep ↔
        predicates.1 enc sep ∧
          MathlibExt.InformationTheory.IsPrefixFree (fun w : Set.range enc => w.val))}

end InformationTheory
