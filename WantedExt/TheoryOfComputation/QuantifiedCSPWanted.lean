/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.QuantifiedCSP
public import MathlibExt.Computability.Complexity
public import MathlibExt.TheoryOfComputation.ConstraintSatisfaction

/-!
# Quantified constraint satisfaction: PSPACE, PSPACE-completeness, and CSP(Γ) versus QCSP(Γ + 1)

For a finite constraint language `Γ` (a well-formed template), `QCSP(Γ)` is in `PSPACE`; the
QCSP of the Boolean 3-clause relations is `PSPACE`-complete; and adding to the domain a new
element, which appears in no relation, makes `CSP(Γ)` and `QCSP(Γ + 1)` polynomially equivalent.
`PSPACE` is the class `Cslib.Complexity.Classes.PSPACE` of decision problems whose language lies
in the multi-tape class `Cslib.Turing.MultiTapeTM.Classes.PSPACE`, and reductions are
polynomial-time many-one reductions (`Cslib.Complexity.PolyManyOneRed`).

Source: D. Zhuk and B. Martin, *QCSP Monsters and the Demise of the Chen Conjecture*,
read as arXiv:1907.00239v4 (§1, p. 1).
-/

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.QCSP

open MetaMathlibExt.Complexity.CSP

/-- **QCSP(Γ) is in PSPACE.** For every well-formed template $A$ (finitely many relation
symbols, each of arity at least $1$, on the finite nonempty domain
$D = \{0, \dots, |A| - 1\}$, where $|A|$ is the size of the domain, with one list of tuples per
symbol, every listed tuple having the arity of its symbol and entries in $D$), the decision
problem $\mathrm{QCSP}(A)$ lies in the class PSPACE of decision problems: the set of bitstrings it
accepts lies in the multi-tape class $\mathrm{PSPACE}$, the union over
$d \in \mathbb{N}$ of $\mathrm{DSPACE}(n \mapsto n^d)$.

Source: D. Zhuk and B. Martin, *QCSP Monsters and the Demise of the Chen Conjecture*,
read as arXiv:1907.00239v4 (§1, p. 1, and §3, p. 10, for the problem). The source does not
prove this inclusion. -/
public theorem_wanted qcsp_mem_pspace (A : FinRelStruct) (hA : TemplateWellFormed A) :
    qcspDec A ∈ Cslib.Complexity.Classes.PSPACE

/-- **The QCSP of the Boolean 3-clause relations is PSPACE-complete.** Let $\Gamma_3$ be the
template on the domain $\{0, 1\}$ whose eight ternary relations are the
sets $\{0, 1\}^3 \setminus \{t\}$ for $t \in \{0, 1\}^3$, the sets of satisfying assignments of
the eight 3-clauses on three variables; listing $\{0, 1\}^3$ in lexicographic order as
$t_0, \dots, t_7$, the relation symbol $k$ carries $\{0, 1\}^3 \setminus \{t_k\}$. An instance of
$\mathrm{QCSP}(\Gamma_3)$ is thus a quantified Boolean formula whose matrix is a conjunction of
3-clauses. Then $\mathrm{QCSP}(\Gamma_3)$ lies in the class PSPACE of decision problems, and
every decision problem in PSPACE has a polynomial-time many-one reduction to it.

Source: D. Zhuk and B. Martin, *QCSP Monsters and the Demise of the Chen Conjecture*,
read as arXiv:1907.00239v4 (§1, p. 1, which states the PSPACE-completeness of Quantified
3-Satisfiability with a reference to F. Börner, A. A. Bulatov, H. Chen, P. Jeavons and
A. A. Krokhin, *The complexity of constraint satisfaction games and QCSP*, Information and
Computation 207(9) (2009)). The source does not prove it. -/
public theorem_wanted qcsp_boolean3Clause_pspace_complete :
    qcspDec boolean3ClauseTemplate ∈ Cslib.Complexity.Classes.PSPACE ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ Cslib.Complexity.Classes.PSPACE →
          Cslib.Complexity.PolyManyOneRed L (qcspDec boolean3ClauseTemplate)

/-- **CSP(Γ) and QCSP(Γ + 1) are polynomially equivalent.** Let $A$ be a well-formed template
(finitely many relation symbols, each of arity at least $1$, on the finite nonempty domain
$D = \{0, \dots, |A| - 1\}$, where $|A|$ is the size of the domain, with one list of tuples per
symbol, every listed tuple having the arity of its symbol and entries in $D$), and let $A + 1$ be
the template with the domain $\{0, \dots, |A|\}$ and the relations of $A$, so that the new element
$|A|$ appears in no relation. Then $\mathrm{CSP}(A)$ has a polynomial-time many-one reduction to
$\mathrm{QCSP}(A + 1)$, and $\mathrm{QCSP}(A + 1)$ has a polynomial-time many-one reduction to
$\mathrm{CSP}(A)$.

Source: D. Zhuk and B. Martin, *QCSP Monsters and the Demise of the Chen Conjecture*,
read as arXiv:1907.00239v4 (§1, p. 1, which states it as well known). The source does not
prove it. -/
public theorem_wanted csp_polyEquiv_qcsp_addIsolatedElement (A : FinRelStruct)
    (hA : TemplateWellFormed A) :
    Cslib.Complexity.PolyManyOneRed (cspDec A) (qcspDec (addIsolatedElement A)) ∧
      Cslib.Complexity.PolyManyOneRed (qcspDec (addIsolatedElement A)) (cspDec A)

end MetaMathlibExt.Complexity.QCSP
