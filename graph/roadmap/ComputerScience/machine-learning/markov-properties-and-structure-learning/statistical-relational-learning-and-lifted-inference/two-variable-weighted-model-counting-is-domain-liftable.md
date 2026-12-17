# Weighted model counting for two-variable sentences is polynomial in the domain size

For sentences that use at most two variables, the weighted first-order model count can be computed in time polynomial in the size of the domain. In the terminology of lifted inference, the two-variable fragment is *domain-liftable*.

**Theorem.** Fix a relational vocabulary $\sigma$ with rational true and false weights and a first-order sentence $\Phi$ over $\sigma$, with equality, in which at most two distinct variables occur (the fragment $\mathrm{FO}^2$; variables may be requantified). Then $n \mapsto \mathrm{WFOMC}(\Phi, n, \mathbf w, \bar{\mathbf w})$ is computable in time polynomial in $n$. The same holds for finite conjunctions of such sentences. For a fixed Markov logic network whose formulas each use at most two variables and whose exponentiated weights are positive rationals, the reduction to weighted model counting therefore gives its partition function and the probability of a fixed two-variable sentence in time polynomial in the number of constants.

The result extends to the two-variable fragment with counting quantifiers $\exists^{=k}, \exists^{\le k}, \exists^{\ge k}$. For rational weights there, the running time is polynomial in $n$ and in the bit length of the weights.

**Domain-lifted inference.** An inference procedure is *domain-lifted* for a model, query and evidence when it runs in time polynomial in the sizes $|D_1|, \dots, |D_k|$ of the domains of the logical variables involved. It may be exponential in the vocabulary: in the number of predicates, their arities, and the constants written in the theory, query or evidence. A procedure that is domain-lifted for every model of a class, for atomic queries and evidence given as conjunctions of literals, is *complete* for that class.

**Example.** For $\Phi = \exists x\, \exists y\, (R(x) \wedge S(x, y) \wedge T(y))$, the number of models over $[n]$ is

$$\mathrm{FOMC}(\Phi, n) = 2^{2n + n^2} - \sum_{k=0}^{n} \sum_{l=0}^{n} \binom{n}{k}\binom{n}{l}\, 2^{\,n^2 - kl}.$$

The subtracted sum counts the worlds in which no $S$-edge joins the $k$ elements of $R$ to the $l$ elements of $T$. With tuple-dependent probabilities, the same Boolean query is [#P-hard](../../../databases/probabilistic-databases/the-query-h0-is-sharp-p-hard.md) (Dalvi and Suciu, Proposition 5.2).

The [three-variable hardness theorem](a-three-variable-sentence-with-sharp-p1-complete-model-count.md) gives a boundary for the domain-polynomial guarantee. The [introduction to two-variable logic](../../../../Logic/first-order-logic/undecidable-fragments-of-first-order-logic/two-variable-logic-and-its-extensions/two-variable-logic-and-its-counting-extension.md) uses only unary and binary predicates; here the fixed relational vocabulary may also include higher arities.

**Proof sketch.** Appendix C of Beame et al. reduces the calculation to a universal sentence with a quantifier-free matrix on at most two variables and relations of arity at most two; nullary atoms can be handled by conditioning on their two values. Weighted elimination of existentials uses Lemma 3.3. For binary relations, group the ground constraints by unordered pairs of distinct elements and by diagonal elements. Distinct groups involve disjoint ground atoms, and symmetric weights give the same local count for each group of the same type. With $m$ unary predicates, first fix their $2^m$ truth-pattern cells, then group the assignments by cell sizes. The multinomial coefficient counts assignments with those sizes, and the pair calculation applies within and between cells. Appendix C presents the proof drawing on NeurIPS 2011 and KR 2014.

## Depends on

- [Weighted first-order model count](weighted-first-order-model-count.md)
- [Markov logic network](markov-logic-network.md)
- [The partition function of a Markov logic network is a weighted first-order model count](markov-logic-partition-function-as-weighted-model-count.md)

## Proof depends on

- [Weighted first-order model count](weighted-first-order-model-count.md)
- [The partition function of a Markov logic network is a weighted first-order model count](markov-logic-partition-function-as-weighted-model-count.md)
- [Removing an existential quantifier from a weighted first-order model count](removing-an-existential-quantifier-from-a-weighted-model-count.md)

## Expansion

These are details of the counting procedure derived from the displayed example. Loop over $k,l=0,\ldots,n$. Choose $R$ and $T$ independently: they may overlap, so the number of choices is $\binom nk\binom nl$, not a count of disjoint sets. For each choice, force exactly the $kl$ ordered pairs in $R\times T$ to be absent from $S$ and choose each remaining pair freely, including any unconstrained diagonal pair. This evaluates $(n+1)^2$ summands without enumerating the $2^{2n+n^2}$ labelled worlds. At $n=1$ the query holds in just one of the eight worlds, the one in which all three atoms are true. The polynomial bound is in the domain size for the fixed sentence and symmetric weights; it is not a combined-complexity bound for a varying input formula.

For the signed weights introduced by Skolemization, work with local weighted sums on the disjoint groups rather than normalizing them to probabilities: the weights $1$ and $-1$ have sum zero. For cells with sizes adding to $n$, there are at most $(n+1)^{2^m}$ size vectors before enforcing that sum. For a fixed vocabulary this is polynomial in $n$.

## Sources

- G. Van den Broeck, W. Meert and A. Darwiche, "Skolemization for weighted first-order model counting", in *Proceedings of the 14th International Conference on Principles of Knowledge Representation and Reasoning (KR 2014)*, AAAI Press, 2014; locators in [arXiv:1312.5378v2](https://arxiv.org/abs/1312.5378v2). Section 5, Corollary 6.
- P. Beame, G. Van den Broeck, E. Gribkoff and D. Suciu, "Symmetric weighted first-order model counting", in *Proceedings of the 34th ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2015)*, ACM, 2015, 313–328, [doi:10.1145/2745754.2745760](https://doi.org/10.1145/2745754.2745760); locators in [arXiv:1412.1505v3](https://arxiv.org/abs/1412.1505v3). Manuscript §1, p. 2 and nn. 4–5 (domain liftability, the displayed count and the no-edge explanation); §2, p. 4 (vocabulary with equality); §3.1, p. 5 (data-complexity boundary and Lemma 3.3); Appendix C, pp. 15–16 (arity reduction, pairs, diagonals and unary cells).
- G. Van den Broeck, "On the completeness of first-order knowledge compilation for lifted probabilistic inference", in *Advances in Neural Information Processing Systems 24 (NeurIPS 2011)*, 2011, 1386–1394, [proceedings PDF](https://proceedings.neurips.cc/paper_files/paper/2011/file/846c260d715e5b854ffad5f70a516c88-Paper.pdf). Definition 1 (domain-lifted inference), Definition 10 and Theorem 8 (completeness for 2-WFOMC).
- O. Kuželka, "Weighted first-order model counting in the two-variable fragment with counting quantifiers", *Journal of Artificial Intelligence Research* 70 (2021), 1281–1307, [doi:10.1613/jair.1.12320](https://doi.org/10.1613/jair.1.12320); locators in [arXiv:2007.05619](https://arxiv.org/abs/2007.05619). Definition 3 (domain liftability with rational weights) and Section 7, Theorem 4 (two-variable fragment with counting quantifiers).
- N. Dalvi and D. Suciu, “The dichotomy of probabilistic inference for unions of conjunctive queries”, *Journal of the ACM* 59(6), Article 30 (2012), [authors’ version](https://homes.cs.washington.edu/~suciu/jacm-dichotomy.pdf), Proposition 5.2 (tuple-dependent query hardness).
