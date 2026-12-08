/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.BDD.Quantify
public import Mathlib.Logic.Function.DependsOn

@[expose] public section

namespace MathlibExt.Logic.BDDRelationalProductWanted

open Cslib.Logic.LegacyPL Cslib.Logic.LegacyPL.BDD

/-- Relational product of ordered binary decision diagrams. Variable indices encode the fixed
variable ordering. The lists `kept` and `primed` are disjoint; `tf.eval` represents a switching
function of their union, and `tg.eval` represents a switching function of `primed` alone.

Conjoin the diagrams with `apply` and existentially quantify each primed variable with
`existsVar`, with the first listed variable outermost. The resulting diagram evaluates to
true exactly when one common valuation, agreeing with the given valuation on `kept`, makes
both inputs true. Its evaluation depends only on the kept variables. If both inputs are
ROBDDs, the result is an ROBDD and is the unique ROBDD representing that function.

In symbolic model checking, taking `tf` to represent the transition relation and `tg` the
state set renamed to primed variables gives the states with a successor in that set.

Source: J.-P. Katoen, *Model Checking*, RWTH Aachen University, 2019/20, Lecture 18,
"Reduced Ordered Binary Decision Diagrams" (logical operations, quantification, canonicity),
https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec18.pdf;
Lecture 19, "Symbolic Model Checking with BDDs" (symbolic predecessor),
https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec19.pdf. -/
public theorem_wanted relational_product_spec
    (kept primed : List Nat) (hdisj : kept.Disjoint primed) (tf tg : BDD)
    (horderedF : OrderedFrom 0 tf) (horderedG : OrderedFrom 0 tg)
    (hdepF : DependsOn tf.eval {i | i ∈ kept ∨ i ∈ primed})
    (hdepG : DependsOn tg.eval {i | i ∈ primed}) :
    let r := primed.foldr existsVar (apply (· && ·) tf tg)
    (∀ σ : Nat → Bool, r.eval σ = true ↔
      ∃ ρ : Nat → Bool, (∀ i ∈ kept, ρ i = σ i) ∧
        tf.eval ρ = true ∧ tg.eval ρ = true) ∧
    DependsOn r.eval {i | i ∈ kept} ∧
    (IsROBDD tf → IsROBDD tg →
      IsROBDD r ∧ ∀ u : BDD, IsROBDD u →
        (∀ σ : Nat → Bool, u.eval σ = r.eval σ) → u = r)

end MathlibExt.Logic.BDDRelationalProductWanted
