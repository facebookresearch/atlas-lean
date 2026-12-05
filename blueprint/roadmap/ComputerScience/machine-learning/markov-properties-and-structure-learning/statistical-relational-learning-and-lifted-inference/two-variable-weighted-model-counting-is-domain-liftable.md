# Weighted model counting for two-variable sentences is polynomial in the domain size

For sentences that use at most two variables, the weighted first-order model count can be computed in time polynomial in the size of the domain. In the terminology of lifted inference, the two-variable fragment is *domain-liftable*.

**Theorem.** Fix a relational vocabulary $\sigma$ with rational true and false weights and a first-order sentence $\Phi$ over $\sigma$, with equality, in which at most two distinct variables occur (the fragment $\mathrm{FO}^2$; variables may be requantified). Then $n \mapsto \mathrm{WFOMC}(\Phi, n, \mathbf w, \bar{\mathbf w})$ is computable in time polynomial in $n$. The same holds for finite conjunctions of such sentences. For a fixed Markov logic network whose formulas each use at most two variables and whose exponentiated weights are positive rationals, the reduction to weighted model counting therefore gives its partition function and the probability of a fixed two-variable sentence in time polynomial in the number of constants.

The result extends to the two-variable fragment with counting quantifiers $\exists^{=k}, \exists^{\le k}, \exists^{\ge k}$. For rational weights there, the running time is polynomial in $n$ and in the bit length of the weights.

**Domain-lifted inference.** An inference procedure is *domain-lifted* for a model, query and evidence when it runs in time polynomial in the sizes $|D_1|, \dots, |D_k|$ of the domains of the logical variables involved. It may be exponential in the vocabulary: in the number of predicates, their arities, and the constants written in the theory, query or evidence. A procedure that is domain-lifted for every model of a class, for atomic queries and evidence given as conjunctions of literals, is *complete* for that class.

**Example.** For $\Phi = \exists x\, \exists y\, (R(x) \wedge S(x, y) \wedge T(y))$, the number of models over $[n]$ is

$$\mathrm{FOMC}(\Phi, n) = 2^{2n + n^2} - \sum_{k=0}^{n} \sum_{l=0}^{n} \binom{n}{k}\binom{n}{l}\, 2^{\,n^2 - kl}.$$

The subtracted sum counts the worlds in which no $S$-edge joins the $k$ elements of $R$ to the $l$ elements of $T$. To compute it, loop over $k,l=0,\ldots,n$. Choose $R$ and $T$ independently: they may overlap, so the number of choices is $\binom nk\binom nl$, not a count of disjoint sets. For each choice, force exactly the $kl$ ordered pairs in $R\times T$ to be absent from $S$ and choose each remaining pair freely, including any unconstrained diagonal pair. This evaluates $(n+1)^2$ summands without enumerating the $2^{2n+n^2}$ labelled worlds. At $n=1$ the query holds in just one of the eight worlds, the one in which all three atoms are true. The polynomial bound is in the domain size for the fixed sentence and symmetric weights; it is not a combined-complexity bound for a varying input formula. The corresponding problem with tuple-dependent weights is $\#P$-hard.

Two variables are the limit: there is a sentence with three variables whose model count is $\#P_1$-complete.

**Proof sketch.** (1) Scott-type reduction: transform Φ into an equi-countable FO² sentence ∀x∀y ψ(x,y), with ψ quantifier-free and all symbols of arity at most 2. Existentials are removed by the Skolemization lemma with weights (1, −1) on fresh symbols. (2) If only binary symbols occur, the lineage factorizes over unordered pairs {a,b} and diagonal elements, giving WFOMC = p_1^{n(n−1)/2} p_2^n up to the weight normalization. (3) With unary symbols, sum over the 2^m unary cells with multinomial counts, (n+1)^{2^m} terms, and within a cell assignment apply step (2) to pairs of cells. Steps (1) and (3) are where the source refers to the KR 2014 and NeurIPS 2011 papers.

## Depends on

- [Weighted first-order model count](weighted-first-order-model-count.md)

## Proof depends on

- [Weighted first-order model count](weighted-first-order-model-count.md)
- [The partition function of a Markov logic network is a weighted first-order model count](markov-logic-partition-function-as-weighted-model-count.md)

## Sources

- G. Van den Broeck, W. Meert and A. Darwiche, "Skolemization for weighted first-order model counting", in *Proceedings of the 14th International Conference on Principles of Knowledge Representation and Reasoning (KR 2014)*, AAAI Press, 2014; locators in [arXiv:1312.5378v2](https://arxiv.org/abs/1312.5378v2). Section 5, Corollary 6.
- P. Beame, G. Van den Broeck, E. Gribkoff and D. Suciu, "Symmetric weighted first-order model counting", in *Proceedings of the 34th ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2015)*, ACM, 2015, 313–328, [doi:10.1145/2745754.2745760](https://doi.org/10.1145/2745754.2745760); locators in [arXiv:1412.1505v3](https://arxiv.org/abs/1412.1505v3). Section 1 (data complexity results, including the example and its model-count formula) and Appendix C (proof of PTIME data complexity for FO²).
- G. Van den Broeck, "On the completeness of first-order knowledge compilation for lifted probabilistic inference", in *Advances in Neural Information Processing Systems 24 (NeurIPS 2011)*, 2011, 1386–1394, [proceedings PDF](https://proceedings.neurips.cc/paper_files/paper/2011/file/846c260d715e5b854ffad5f70a516c88-Paper.pdf). Definition 1 (domain-lifted inference), Definition 10 and Theorem 8 (completeness for 2-WFOMC).
- O. Kuželka, "Weighted first-order model counting in the two-variable fragment with counting quantifiers", *Journal of Artificial Intelligence Research* 70 (2021), 1281–1307, [doi:10.1613/jair.1.12320](https://doi.org/10.1613/jair.1.12320); locators in [arXiv:2007.05619](https://arxiv.org/abs/2007.05619). Definition 3 (domain liftability with rational weights) and Section 7, Theorem 4 (two-variable fragment with counting quantifiers).
