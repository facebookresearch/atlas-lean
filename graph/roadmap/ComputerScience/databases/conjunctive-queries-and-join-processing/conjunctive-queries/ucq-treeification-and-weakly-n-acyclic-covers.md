# Treeification of unions of conjunctive queries over the guarded fragment

Let $\tau$ be a finite relational signature consisting of $r$ relation symbols of maximum arity $w$, let $q = \bigvee_i Q_i$ be a Boolean union of conjunctive queries over $\tau$ of formula-length size $|q|$ and height $h = \max_i |Q_i|$ (maximum formula length of a disjunct), and let $\chi_\tau q$ be its [treeification](treeification-of-a-boolean-ucq.md).

1. For every $\tau$-structure $\mathfrak A$, if there is a [guarded tree-decomposable](guarded-bisimulation-invariants-and-weakly-n-acyclic-covers.md) homomorphism $\eta : Q_i \to \mathfrak A$ for some disjunct $Q_i$, then $\mathfrak A \models \chi_\tau q$.
2. Every acyclic Boolean conjunctive query over $\tau$ is equivalent to a sentence of $\mathrm{GF}[\tau]$ (hence so is $\chi_\tau q$), and for every sentence $\phi \in \mathrm{GF}[\tau]$,

    $$
    \phi \models q \iff \phi \models \chi_\tau q.
    $$

3. The formula-length size of $\chi_\tau q$ is at most $r^{O(h)} (hw)^{O(hw)}$, and $\chi_\tau q$ can be constructed in time $|q|\, r^{O(h)} (hw)^{O(hw)}$.
4. For every [weakly $N$-acyclic](guarded-bisimulation-invariants-and-weakly-n-acyclic-covers.md) guarded bisimilar cover $\pi : \mathfrak B \xrightarrow{\sim} \mathfrak A$ of $\tau$-structures, every $\phi \in \mathrm{GF}[\tau]$, and every Boolean union of conjunctive queries $q$ over $\tau$ of height $h \le N$,

    $$
    \mathfrak B \models q \implies \mathfrak A \models \chi_\tau q,
    $$

    and hence $\mathfrak A \models \phi \wedge \neg \chi_\tau q$ implies $\mathfrak B \models \phi \wedge \neg q$.

## Depends on

- [Guarded fragment of first-order logic](../../../../Logic/first-order-logic/undecidable-fragments-of-first-order-logic/guarded-and-fluted-fragments/guarded-fragment.md)
- [Guarded bisimulation invariants and weakly N-acyclic covers](guarded-bisimulation-invariants-and-weakly-n-acyclic-covers.md)
- [Treeification of a Boolean union of conjunctive queries](treeification-of-a-boolean-ucq.md)

## Proof depends on

- [Tree model property of the guarded fragment](tree-model-property-of-the-guarded-fragment.md)

## Sources

- V. Bárány, G. Gottlob and M. Otto, "Querying the Guarded Fragment", *Logical Methods in Computer Science* 10(2:3), 2014, pp. 1–35, doi:10.2168/LMCS-10(2:3)2014 (read in the published version at arXiv:1309.5822v4, <https://arxiv.org/abs/1309.5822v4>), Section 2.3, Lemma 2.4 and Fact 2.5 (pp. 11–12).
