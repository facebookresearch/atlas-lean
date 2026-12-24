# Finite controllability of UCQ entailment for the guarded fragment

Let $\tau$ be a finite relational signature of width $w$, let $\phi \in \mathrm{GF}[\tau]$ be a sentence of the [guarded fragment](../../../../Logic/first-order-logic/undecidable-fragments-of-first-order-logic/guarded-and-fluted-fragments/guarded-fragment.md), and let $q$ be a Boolean [union of conjunctive queries](treeification-of-a-boolean-ucq.md) over $\tau$ of height $h$. Write $\phi \models q$ when $q$ holds in every $\tau$-structure satisfying $\phi$, and $\phi \models_{\mathrm{fin}} q$ when $q$ holds in every finite $\tau$-structure satisfying $\phi$. Then

$$
\phi \models q \iff \phi \models_{\mathrm{fin}} q.
$$

More specifically, if $\phi \wedge \neg q$ is satisfiable, then it has a finite model of size at most $2^{(|\phi| + |\tau|^{O(h)})\,(wh)^{O(wh^2)}}$ (and hence at most $2^{|\phi|\,|q|^{c\,|q|^2}}$ for a constant $c$ depending only on $\tau$).

## Depends on

- [Guarded fragment of first-order logic](../../../../Logic/first-order-logic/undecidable-fragments-of-first-order-logic/guarded-and-fluted-fragments/guarded-fragment.md)
- [Treeification of a Boolean union of conjunctive queries](treeification-of-a-boolean-ucq.md)

## Proof depends on

- [Scott normal form and guarded-bisimulation-invariant satisfiability for the guarded fragment](scott-normal-form-and-invariant-satisfiability-of-gf.md)
- [Treeification of unions of conjunctive queries over the guarded fragment](ucq-treeification-and-weakly-n-acyclic-covers.md)
- [Finite N-conformal and weakly N-acyclic Rosati covers](existence-of-finite-weakly-n-acyclic-rosati-covers.md)

## Sources

- V. Bárány, G. Gottlob and M. Otto, "Querying the Guarded Fragment", *Logical Methods in Computer Science* 10(2:3), 2014, pp. 1–35, doi:10.2168/LMCS-10(2:3)2014 (read in the published version at arXiv:1309.5822v4, <https://arxiv.org/abs/1309.5822v4>), Section 1.3, Theorem 1.2 (p. 5), and Section 4, Theorem 1.2 (p. 21).
