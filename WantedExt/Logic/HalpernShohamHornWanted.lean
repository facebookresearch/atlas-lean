/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.HalpernShohamHorn
public import Mathlib.Basic.Finite.Defs

@[expose] public section

namespace MathlibExt.Logic.HalpernShohamHornWanted

open Cslib.Logic.HalpernShohamHorn

universe u v

/-- The satisfiability language of a Horn fragment of Halpern–Shoham interval logic.
Membership requires the selected modal fragment, the core restriction when `core = true`,
and truth at some interval of some valuation on some linear order in `orders`.

The imported model uses `NonemptyInterval`, including punctual intervals, and the twelve
endpoint tests of Allen's relations. In particular, `afterBar` tests the target interval's
length, so its strict interpretation need not be the converse of `after`. Literals allow
truth, falsity, atoms, diamonds and boxes; formulas allow literals, global universal Horn
clauses and conjunctions. The core permits unary implications and binary clauses concluding
falsity. `fragment = .both`, `.diamonds` and `.boxes` select the full, diamond-only and box-only
Horn fragments, respectively.

`semantics` chooses strict or weak comparisons independently for each relation; the constant
choices `fun _ => .strict` and `fun _ => .weak` give the irreflexive and reflexive semantics.
The order classes `fun T order => @IsDiscrete T order` and `fun T _ => Finite T` give discrete
and finite linear orders. Discreteness requires immediate successors at nonmaximal points
and immediate predecessors at nonminimal points.

Source: D. Bresolin et al., "Horn fragments of the Halpern–Shoham interval temporal logic",
ACM Transactions on Computational Logic 18(3), Article 22 (2017), §§1–2,
[arXiv:1604.03515v5](https://arxiv.org/abs/1604.03515v5), doi:10.1145/3105909. -/
public def_wanted hornSatisfiability (Atom : Type v)
    (orders : (T : Type u) → LinearOrder T → Prop)
    (semantics : Semantics) (fragment : Fragment) (core : Bool) :
    { language : Set (Formula Atom) //
      ∀ φ : Formula Atom, φ ∈ language ↔
        φ.InFragment fragment ∧ (core = true → φ.IsCore) ∧
          φ.Satisfiable orders semantics }

end MathlibExt.Logic.HalpernShohamHornWanted
