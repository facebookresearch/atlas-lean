# Weighted first-order model count

The weighted first-order model count sums, over all finite structures with domain $\{1, \dots, n\}$ that satisfy a sentence, a weight determined by how many atoms of each relation are true. It is the common target to which lifted inference reduces probabilistic queries.

**Definition (symmetric weighted first-order model count).** Fix a relational vocabulary $\sigma = (R_1, \dots, R_m)$, where $R_i$ has arity $a_i$, together with equality. A *weighted vocabulary* adds real numbers $w_i$ and $\bar w_i$ for each $R_i$. For a domain size $n \ge 1$, let $\mathrm{Tup}(n)$ be the set of ground atoms $R_i(b_1, \dots, b_{a_i})$ with $b_j \in [n] = \{1, \dots, n\}$, so $|\mathrm{Tup}(n)| = \sum_i n^{a_i}$. A world is a subset $D \subseteq \mathrm{Tup}(n)$, the set of true atoms, read as a $\sigma$-structure with domain $[n]$, with equality interpreted as identity. For a first-order sentence $\Phi$ over $\sigma$,

$$\mathrm{WFOMC}(\Phi, n, \mathbf{w}, \bar{\mathbf{w}}) = \sum_{D \subseteq \mathrm{Tup}(n),\ D \models \Phi}\ \prod_{i=1}^{m} w_i^{\,N_i(D)}\ \bar w_i^{\,n^{a_i} - N_i(D)},$$

where $N_i(D)$ is the number of $R_i$-atoms in $D$. The case $w_i = \bar w_i = 1$ for all $i$ is the *first-order model count* $\mathrm{FOMC}(\Phi, n)$, the number of models of $\Phi$ with domain $[n]$. In the *data complexity* of $\Phi$, the sentence and weights are fixed and the only input is $n$, written in unary.

Equivalently, $\mathrm{WFOMC}(\Phi, n, \mathbf w, \bar{\mathbf w})$ is the weighted model count of the propositional lineage of $\Phi$ over $\mathrm{Tup}(n)$. That lineage is obtained by replacing $\exists x$ by a disjunction and $\forall x$ by a conjunction over $[n]$, $a = b$ by true or false, and atoms by propositional variables, each atom of $R_i$ weighted $w_i$ when true and $\bar w_i$ when false. If $0 \le p_i \le 1$, $w_i = p_i$ and $\bar w_i = 1 - p_i$, the count is the probability that $\Phi$ holds when each atom of $R_i$ is true independently with probability $p_i$. When the probabilities are rational, this is the query probability in the linked tuple-independent database model on the complete structure over $[n]$; the finite probability identity itself also holds for real probabilities in $[0,1]$.

**What is counted.** The domain is labelled: structures related by a permutation of $[n]$ are counted separately if their sets of true ground atoms differ. Equality is interpreted as identity.

**Examples.** For $\Phi = \exists y\, S(y)$ with $S$ unary,

$$\mathrm{WFOMC}(\Phi, n, w_S, \bar w_S) = (w_S + \bar w_S)^n - \bar w_S^{\,n},$$

since only the world with no true $S$-atom fails. For $\Phi = \forall x\, \exists y\, R(x, y)$, Beame et al. give

$$\mathrm{WFOMC}(\Phi, n, w_R, \bar w_R) = \big((w_R + \bar w_R)^n - \bar w_R^{\,n}\big)^n, \qquad \mathrm{FOMC}(\Phi, n) = (2^n - 1)^n.$$

## Depends on

- [Tuple-independent probabilistic databases and query probability](../../../databases-and-information-retrieval/schema-dependencies-and-data-exchange/probabilistic-databases/tuple-independent-probabilistic-databases.md)

## Proof depends on

None.

## Expansion

The following checks unpack the definition. For example, on $[2]$ with one unary relation $S$, exactly two worlds satisfy “exactly one element satisfies $S$”: either $S(1)$ alone or $S(2)$ alone. Their combined weight is $2w_S\bar w_S$, not $w_S\bar w_S$. An impossible sentence contributes the empty sum, zero; a ground atom not constrained by the sentence still contributes its true or false weight.

For the second displayed example, fix one row of $R$. Of all its Boolean assignments only the all-false row is forbidden. Different rows use disjoint atoms, so their weights multiply, giving the $n$th power.

## Sources

- P. Beame, G. Van den Broeck, E. Gribkoff and D. Suciu, "Symmetric weighted first-order model counting", in *Proceedings of the 34th ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2015)*, ACM, 2015, 313–328, [doi:10.1145/2745754.2745760](https://doi.org/10.1145/2745754.2745760); locators in [arXiv:1412.1505v3](https://arxiv.org/abs/1412.1505v3). Manuscript p. 2 (unary input), p. 3 n. 8 (labelled structures), and §2, p. 4 (WMC, lineage, symmetric WFOMC, complexity conventions, and both displayed examples).
- G. Van den Broeck, N. Taghipour, W. Meert, J. Davis and L. De Raedt, "Lifted probabilistic inference by first-order knowledge compilation", in *Proceedings of the 22nd International Joint Conference on Artificial Intelligence (IJCAI 2011)*, AAAI Press, 2011, 2178–2185, [doi:10.5591/978-1-57735-516-8/IJCAI11-363](https://doi.org/10.5591/978-1-57735-516-8/IJCAI11-363). Section 3.1 (weighted first-order model counting) and Example 2 (reification of a Markov logic network), p. 2179.
- O. Kuželka, "Weighted first-order model counting in the two-variable fragment with counting quantifiers", *Journal of Artificial Intelligence Research* 70 (2021), 1281–1307, [doi:10.1613/jair.1.12320](https://doi.org/10.1613/jair.1.12320); locators in [arXiv:2007.05619](https://arxiv.org/abs/2007.05619). Section 2, Definitions 1–2 (cardinality form of WFOMC).
