/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Logics.Nfer.Basic

/-!
# Satisfiability of data-free nfer specifications is undecidable

Kauffman, Larsen and Zimmermann show that it is undecidable whether some event trace makes a
data-free nfer specification produce an interval with a given identifier. Specifications are
those of `CSLibExt.Logics.Nfer.Basic`: identifiers are natural numbers and a specification is a
list of rules, so an instance of the problem, a specification together with a list of input
identifiers and a target identifier, is a `Primcodable` datum. The source admits only
specifications in which no exclusive rule lies on a cycle of the dependency graph, so the problem
is a promise problem: undecidability says that no predicate decidable by a multi-stack machine
agrees with satisfiability on every well-formed specification.

## References

* Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free Nfer*,
  Runtime Verification (RV 2024), Lecture Notes in Computer Science 15191, Springer, 2024,
  pp. 174–191, https://doi.org/10.1007/978-3-031-74234-7_11; the syntax and semantics of data-free
  nfer, the satisfiability problem and the undecidability theorem, read in arXiv:2407.03155v4.
-/

namespace Cslib.Nfer

open Cslib.Decidability

/-- **Satisfiability of data-free nfer specifications is undecidable.** Consider triples
$(D, \Sigma', \eta_T)$ of a data-free nfer specification $D$, a list of rules over identifiers in
$\mathbb{N}$, a list $\Sigma'$ of input identifiers and a target identifier $\eta_T \in \mathbb{N}$,
encoded by the primitive recursive encoding built from those of rules, lists, pairs and natural
numbers. No predicate $p$ on such triples that is decidable by a multi-stack machine agrees with
satisfiability on every well-formed specification: there is no such $p$ with
$p(D, \Sigma', \eta_T)$ equivalent, for every specification $D$ in which no exclusive rule lies
on a cycle of the dependency graph and all $\Sigma'$ and $\eta_T$, to $D$ being satisfiable for
$\Sigma'$ and $\eta_T$, that is, to the existence of a nonempty trace whose events all have
identifiers in $\Sigma'$ and whose evaluation by $D$, along every evaluation order of $D$,
contains an interval with identifier $\eta_T$.

Source: Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free
Nfer*, Runtime Verification (RV 2024), Lecture Notes in Computer Science 15191, Springer, 2024,
pp. 174–191, https://doi.org/10.1007/978-3-031-74234-7_11; the syntax and semantics of data-free
nfer, the satisfiability problem and the undecidability theorem, read in arXiv:2407.03155v4. -/
public theorem_wanted not_tm2Decidable_satisfiable :
    ¬∃ p : Specification × List ℕ × ℕ → Prop, TM2Decidable p ∧
      ∀ (D : Specification) (inputs : List ℕ) (target : ℕ), D.WellFormed →
        (p (D, inputs, target) ↔ D.Satisfiable inputs target)

end Cslib.Nfer
