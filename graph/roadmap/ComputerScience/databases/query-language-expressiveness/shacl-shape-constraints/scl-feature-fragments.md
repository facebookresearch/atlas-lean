# Shape Constraint Logic: paths, constraints and sentences

Shape Constraint Logic (SCL) writes an RDF triple with subject $a$, predicate $R$ and object $b$ as $R(a,b)$. In particular, $\mathit{isA}(a,c)$ represents an `rdf:type` triple. The vocabulary also has RDF-term constants $c$, unary shape predicates $s$ and unary filter predicates $F$.

In the base fragment a path $\pi(x,y)$ is a binary predicate $R(x,y)$ or its converse $R(y,x)$. A constraint $\psi(x)$ is built from $\top$, $x=c$, $F(x)$ and $s(x)$ by negation, conjunction and the rule $\exists y\,(\pi(x,y)\land\psi(y))$. A sentence is $\top$, a conjunction of sentences, or one of the following axioms:

- **Target:** $s(c)$, $\forall x\,(\mathit{isA}(x,c)\to s(x))$, or $\forall x\,y\,(R^{\pm}(x,y)\to s(x))$, where the sign selects a predicate or its converse.
- **Constraint:** $\forall x\,(s(x)\leftrightarrow\psi(x))$.

A fragment name gives exactly the features added to the base grammar. For paths these are **S**, sequence (relational composition); **Z**, zero or one (union with identity); **A**, alternative (union); and **T**, zero or more (reflexive transitive closure). For constraints they are:

- **D**, disjointness: no $y$ satisfies both $\pi(x,y)$ and $R(x,y)$.
- **E**, equality (`sh:equals`): $\forall y\,(\pi(x,y)\leftrightarrow R(x,y))$.
- **O**, order: $\forall y\,z\,((\pi(x,y)\land R(x,z))\to y\mathrel{\rho}z)$, with $\rho$ one of $<,\leq,>,\geq$. The restriction called **O′** permits only $<$ and $\leq$.
- **C**, cardinality: for a natural number $n$, at least $n$ distinct $y$ satisfy $\pi(x,y)\land\psi(y)$ (qualified value shapes in SHACL).

In D, E and O the second path is a single forward property $R$, not another arbitrary path. The count threshold $1$ is already expressible in the base grammar.

## Depends on

- [Binary relations](../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/binary-relation.md)
- [Composition, converse, union and identity for relations](../../../../Logic/first-order-logic/undecidable-fragments-of-first-order-logic/calculus-of-relations/calculus-of-relations.md)
- [Iteration of a relation by reflexive transitive closure](../../../../Logic/modal-logic/propositional-dynamic-logic/relational-interpretation-of-pdl-programs/to-relation-star.md)

## Proof depends on

None; these are grammar rules.

## Expansion

Separate the vocabulary of RDF terms and filters from the mutually defined path and constraint syntax. The T constructor uses arbitrary finite iteration, not a fixed-length sequence.

## Sources

- P. Pareti, G. Konstantinidis and F. Mogavero, [*Satisfiability and containment of recursive SHACL*](https://doi.org/10.1016/j.websem.2022.100721), *Journal of Web Semantics* 74 (2022), 100721. [arXiv:2108.13063v2](https://arxiv.org/pdf/2108.13063v2), §2, §4.1, Definition 10 and Tables 3–4; §7, discussion of the base grammar.
