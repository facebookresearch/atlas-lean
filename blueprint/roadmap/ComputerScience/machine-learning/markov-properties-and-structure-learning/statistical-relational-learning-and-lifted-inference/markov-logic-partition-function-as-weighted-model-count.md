# The partition function of a Markov logic network is a weighted first-order model count

Inference in a Markov logic network reduces to weighted first-order model counting. Each weighted formula is reified by a fresh relation whose weight carries the formula's weight.

**Theorem.** Let $L = \{(F_1, w_1), \dots, (F_k, w_k)\}$ be a Markov logic network over a function-free relational vocabulary $\sigma$, where $F_i$ has free variables $\bar x_i$ of length $k_i$. Let $f_1, \dots, f_k$ be fresh relation symbols, $f_i$ of arity $k_i$, and let

$$T = \bigwedge_{i=1}^{k} \forall \bar x_i\, \big(f_i(\bar x_i) \leftrightarrow F_i(\bar x_i)\big).$$

Give each $f_i$ the weights $w(f_i) = e^{w_i}$ and $\bar w(f_i) = 1$, and give every relation of $\sigma$ the weights $w = \bar w = 1$. Identify a set of $n$ constants under unique names and domain closure with the domain $[n]$. Then the partition function of the ground network is

$$Z_{L,[n]} = \mathrm{WFOMC}(T, n, w, \bar w),$$

and for every sentence $Q$ over $\sigma$,

$$P_{L,[n]}(Q) = \frac{\mathrm{WFOMC}(T \wedge Q, n, w, \bar w)}{\mathrm{WFOMC}(T, n, w, \bar w)}.$$

**Variant with a hard clause.** Beame et al. use a multiplicative weight where the network above uses a log-weight: their factor is $e^{w_i}$ here. Suppose every $w_i \ne 0$. Replace each weighted formula by the clause $\forall \bar x_i\, (R_i(\bar x_i) \lor F_i(\bar x_i))$ with a fresh $R_i$ of weights $w(R_i) = 1/(e^{w_i} - 1)$ and $\bar w(R_i) = 1$. A tuple then contributes $1/(e^{w_i} - 1)$ when $F_i$ fails and $e^{w_i}/(e^{w_i} - 1)$ when it holds, in the ratio $1 : e^{w_i}$. The common per-tuple factor cancels when computing query probabilities. For $w_i < 0$ these weights are negative.

**Proof.** Fix the labelled domain. Map each original world $x$ to the expansion that interprets $f_i$ as the set of tuples satisfying $F_i$ in $x$. This is a model of $T$. Forgetting the fresh relations is its inverse: each biconditional forces every tuple of $f_i$ once the original relations are fixed. The expansion therefore contributes exactly once, with weight

$$
\prod_{i=1}^{k}(e^{w_i})^{n_i(x)}=\exp\!\left(\sum_{i=1}^{k}w_i n_i(x)\right).
$$

Summing over worlds gives $Z$. The sum is positive: at least one original world exists and all of its factors are positive, even when a log-weight is negative or zero. Because $Q$ uses only the original symbols, the same bijection restricts to the worlds satisfying $Q$; dividing their weight by $Z$ gives the query probability.

## Depends on

- [Markov logic network](markov-logic-network.md)
- [Weighted first-order model count](weighted-first-order-model-count.md)

## Proof depends on

- [Markov logic network](markov-logic-network.md)
- [Weighted first-order model count](weighted-first-order-model-count.md)

## Expansion

The global scale and the following two-constant example are derived here. In the hard-clause variant the extension is **not** unique. A false grounding forces $R_i$ true; at a true grounding both values of $R_i$ are allowed and their weights must be added. The common scale factor cancels in the quotient. A zero log-weight is harmless for the biconditional construction but makes the alternative weight $1/(e^{w_i}-1)$ undefined.

For formula $i$ there are $n^{k_i}$ groundings, and each contributes its original factor multiplied by $1/(e^{w_i}-1)$. Thus the resulting count is $Z_{L,[n]} \prod_i (e^{w_i} - 1)^{-n^{k_i}}$, so ratios of counts again give $P_{L,[n]}(Q)$.

**Example.** For $L = \{(\mathrm{Smokes}(x) \Rightarrow \mathrm{Cancer}(x), 1.3)\}$ and $n = 2$, both constructions reproduce $Z = (3e^{1.3} + 1)^2$, the second up to the factor $(e^{1.3} - 1)^{-2}$.

## Sources

- G. Van den Broeck, N. Taghipour, W. Meert, J. Davis and L. De Raedt, "Lifted probabilistic inference by first-order knowledge compilation", in *Proceedings of the 22nd International Joint Conference on Artificial Intelligence (IJCAI 2011)*, AAAI Press, 2011, 2178–2185, [doi:10.5591/978-1-57735-516-8/IJCAI11-363](https://doi.org/10.5591/978-1-57735-516-8/IJCAI11-363). Section 3.1 (weighted first-order model counting) and Example 2 (reification of a Markov logic network), p. 2179.
- P. Beame, G. Van den Broeck, E. Gribkoff and D. Suciu, "Symmetric weighted first-order model counting", in *Proceedings of the 34th ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2015)*, ACM, 2015, 313–328, [doi:10.1145/2745754.2745760](https://doi.org/10.1145/2745754.2745760); locators in [arXiv:1412.1505v3](https://arxiv.org/abs/1412.1505v3). Manuscript §1, Example 1.2 and n. 3, p. 2 (the hard-clause construction, its per-grounding contributions and their ratio); §2, pp. 4–5 (signed weights when the multiplicative factor is below 1).
- O. Kuželka, [Weighted First-Order Model Counting in the Two-Variable Fragment With Counting Quantifiers](https://doi.org/10.1613/jair.1.12320), *Journal of Artificial Intelligence Research* 70 (2021), 1281–1307, §2.4.1, p. 1286, Eq. (1) and the displayed WFOMC ratio for the marginal probability of a sentence.
