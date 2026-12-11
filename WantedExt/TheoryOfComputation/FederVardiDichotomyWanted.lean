/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.TheoryOfComputation.ConstraintSatisfaction

@[expose] public section

namespace MetaMathlibExt.Complexity.CSP

/-- **Feder–Vardi dichotomy theorem.** Let $\mathbb{A} = (\sigma, n, (R_s)_{s < |\sigma|})$ be a
well-formed finite relational template (`TemplateWellFormed A`): a finite relational signature
$\sigma$ of relation symbols with positive arities $r_s \ge 1$, a finite nonempty domain
$\{0, \dots, n - 1\}$ with $n \ge 1$, and for each symbol $s$ a finite list of tuples
$R_s \subseteq \{0, \dots, n - 1\}^{r_s}$ (empty signatures, empty relations, and the one-element
domain $n = 1$ are included). Let $\mathrm{CSP}(\mathbb{A})$ (`cspDec A`) be the decision problem
on finite bitstrings that accepts a bitstring $x$ if and only if $x$ decodes, under the canonical
bitstring encoding of finite relational structures (with binary natural-number encoding), to a
well-formed finite $\sigma$-structure $\mathbb{X}$ with nonempty domain admitting a homomorphism
$\mathbb{X} \to \mathbb{A}$, and rejects undecodable, malformed, empty-domain, or wrong-signature
bitstrings. Then $\mathrm{CSP}(\mathbb{A})$ belongs to $\mathsf{P}$ (computable in polynomial
time by a deterministic multi-stack Turing machine on canonical bitstring encodings) or is
$\mathsf{NP}$-complete (belongs to $\mathsf{NP}$ and is $\mathsf{NP}$-hard under polynomial-time
many-one reductions).

The disjunction is inclusive and therefore holds without assuming $\mathsf{P} \neq \mathsf{NP}$;
it rules out $\mathsf{NP}$-intermediate finite-template constraint satisfaction problems. Proposed
as the CSP dichotomy conjecture by Feder and Vardi (1993, 1998), it was proved independently in
2017 by Bulatov and by Zhuk.

Sources:
- Tomás Feder and Moshe Y. Vardi, "Monotone monadic SNP and constraint satisfaction", *Proceedings
  of the Twenty-Fifth Annual ACM Symposium on Theory of Computing (STOC 1993)*; journal version:
  "The Computational Structure of Monotone Monadic SNP and Constraint Satisfaction: A Study through
  Datalog and Group Theory", *SIAM Journal on Computing* 28(1) (1998), Section 1.
- Andrei A. Bulatov, "A Dichotomy Theorem for Nonuniform CSPs", *2017 IEEE 58th Annual Symposium
  on Foundations of Computer Science (FOCS 2017)*, doi:10.1109/FOCS.2017.37, arXiv:1703.03021,
  Theorem 1.
- Dmitriy Zhuk, "A Proof of CSP Dichotomy Conjecture", *2017 IEEE 58th Annual Symposium on
  Foundations of Computer Science (FOCS 2017)*, doi:10.1109/FOCS.2017.38; journal version: "A Proof
  of the CSP Dichotomy Conjecture", *Journal of the ACM* 67(5) (2020), doi:10.1145/3402029,
  arXiv:1704.01914, Section I (Conjecture 1). -/
public theorem_wanted feder_vardi_dichotomy (A : FinRelStruct) (hA : TemplateWellFormed A) :
    cspDec A ∈ Cslib.Complexity.P ∨ Cslib.Complexity.NPComplete (cspDec A)

end MetaMathlibExt.Complexity.CSP
