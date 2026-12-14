# Barany-Gottlob-Otto: query answering over the guarded fragment is finitely controllable

For guarded first-order theories and unions of conjunctive queries, entailment over all models coincides with entailment over finite models, and deciding it is 2EXPTIME-complete; in particular finite and unrestricted query answering agree for guarded TGDs.

**Theorem (Bárány, Gottlob and Otto, 2014).** Let $\varphi$ be a sentence of the guarded fragment of first-order logic, with constants allowed, over a finite relational signature, and let $Q$ be a Boolean union of conjunctive queries over the same signature, possibly with constants. Then $Q$ is true in every model of $\varphi$ if and only if $Q$ is true in every finite model of $\varphi$. Moreover, deciding, given $\varphi$ and $Q$, whether $\varphi \models Q$ is $2\mathsf{EXPTIME}$-complete. In particular finite and unrestricted conjunctive query answering coincide under guarded TGDs, with a finite database of ground facts.

## Expansion

A guarded TGD $\forall \bar x \bar y\, (G(\bar x, \bar y) \wedge \beta \to \exists \bar z\, \psi(\bar x, \bar z))$, with a body atom $G$ containing all body variables, is not itself a guarded formula when its head has several atoms: in $R(x) \to \exists y \exists z\, (S(x, y) \wedge T(x, z) \wedge U(y, z))$ no head atom contains $x, y, z$. It is replaced by the two guarded sentences $\forall \bar x \bar y\, (G(\bar x, \bar y) \to (\beta \to P_\sigma(\bar x)))$ and $\forall \bar x\, (P_\sigma(\bar x) \to \exists \bar z\, (H_\sigma(\bar x, \bar z) \wedge \psi(\bar x, \bar z)))$ with fresh predicates $P_\sigma$ and $H_\sigma$; every model of the TGDs expands to a model of the translation (interpret $P_\sigma$ as the projection of the body matches and $H_\sigma$ as the set of witnessing tuples), and the reduct of every model of the translation is a model of the TGDs, both operations preserving finiteness; database facts are ground atoms. Since $Q$ does not mention the fresh predicates, both entailment and finite entailment are preserved. The main theorem is proved by constructing, for $\varphi$ and every $n$, a finite model of $\varphi$ together with a cover of a (possibly infinite) tree-like model of $\varphi \wedge \neg Q$ such that every homomorphic image of a conjunctive query with at most $n$ variables in the finite model lifts to the tree-like model; this uses the paper's weakly $N$-acyclic covers and not merely the absence of short cycles. Finite controllability for guarded theories is distinct from the finite controllability of inclusion dependencies on main.

Key unstated prerequisites needed before this node is ready for formalization:

- The guarded fragment, guarded bisimulation and the tree-like model property.
- Finite guarded-bisimilar covers that are acyclic up to a given size, and the lifting of small query images.
- The translation of databases and guarded TGDs into guarded sentences.

## Depends on

- [Guarded fragment of first-order logic](../../../../Logic/first-order-logic/undecidable-fragments-of-first-order-logic/guarded-and-fluted-fragments/guarded-fragment.md)
- [Guarded and weakly guarded tuple-generating dependencies](../guarded-tgds/guarded-and-weakly-guarded-tgds.md)

## Proof depends on

- [Guarded fragment of first-order logic](../../../../Logic/first-order-logic/undecidable-fragments-of-first-order-logic/guarded-and-fluted-fragments/guarded-fragment.md)
- [Guarded and weakly guarded tuple-generating dependencies](../guarded-tgds/guarded-and-weakly-guarded-tgds.md)

## Sources

- V. Bárány, G. Gottlob and M. Otto, "Querying the guarded fragment", Logical Methods in Computer Science 10(2) (2014), Paper 3, [doi:10.2168/LMCS-10(2:3)2014](https://doi.org/10.2168/LMCS-10%282:3%292014) (finite controllability of union-of-conjunctive-query answering over guarded theories and its 2EXPTIME-completeness, stated in the abstract and the main theorem of the introduction).
