/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Congruence closure decides conjunctions of ground equalities
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.FirstOrder.GroundCongruenceClosure

@[expose] public section

universe u v w

namespace Cslib.Logic.CongruenceClosureWanted

open FirstOrder FirstOrder.Language Cslib.Logic.GroundCongruence

/-- **Congruence closure decides conjunctions of ground equalities** over uninterpreted
function symbols. Let `L` be a first-order language, whose function symbols of each arity
serve as the uninterpreted function symbols and whose ground terms are `L.Term Empty`. Let `E`
be a finite set of equations and `D` a finite set of disequations between ground terms, and
let `∼` be the congruence closure of `E` on the set of subterms of `E ∪ D` (`CongClosureOn`
on `subtermSet E D`). Then some nonempty `L`-structure evaluates the two sides of every pair
in `E` equally and the two sides of every pair in `D` differently (`Satisfiable`) if and only
if no disequation `s ≠ t` in `D` has `s ∼ t`. Structures interpret the function symbols
arbitrarily; carriers are nonempty, the standard first-order assumption of the sources.
Sources: G. Nelson and D. C. Oppen, "Fast decision procedures based on congruence
closure", Journal of the ACM 27(2):356–364, 1980; R. Nieuwenhuis and A. Oliveras,
"Fast congruence closure and extensions", Information and Computation
205(4):557–580, 2007, Section 2 and Theorem 9; M. Fredrikson, "Deciding
uninterpreted functions (and arrays)", lecture notes for 15-414, Carnegie Mellon
University, 2023, Section 4.1; D. Kroening and O. Strichman, Decision Procedures:
An Algorithmic Point of View, 2nd ed., Springer, 2016. -/
public theorem_wanted congruence_closure_decides_ground_equalities {L : Language.{u, v}}
    {E D : Set (L.Term Empty × L.Term Empty)} (hE : E.Finite) (hD : D.Finite) :
    Satisfiable.{u, v, w} E D ↔
      ∀ s t, (s, t) ∈ D → ¬ CongClosureOn (subtermSet E D) E s t

end Cslib.Logic.CongruenceClosureWanted
