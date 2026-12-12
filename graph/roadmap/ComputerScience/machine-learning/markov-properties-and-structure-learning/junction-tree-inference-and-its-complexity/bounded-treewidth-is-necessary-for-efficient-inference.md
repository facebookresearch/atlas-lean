# Bounded treewidth is necessary for efficient inference in Bayesian networks

Exact inference cannot beat the exponential dependence on treewidth in general: under the exponential time hypothesis no algorithm decides positivity of a Bayesian-network marginal in time subexponential in the treewidth.

**Theorem (necessity of bounded treewidth).** Assume the exponential time hypothesis: 3-SAT on $n$ variables has no algorithm running in time $2^{o(n)}$. Then there is no algorithm that, given a Bayesian network over binary variables with rational conditional probability tables, a variable $X$ and a value $x$, decides whether $P(X=x)>0$ in time $2^{o(\operatorname{tw}(G^{m}))}\cdot\operatorname{poly}(\lvert\text{input}\rvert)$, where $\operatorname{tw}(G^{m})$ is the treewidth of the moral graph of the network.

## Expansion

The reduction encodes a 3-SAT instance in a Bayesian network whose moral graph has treewidth proportional to the number of variables, so a subexponential-in-treewidth algorithm would solve 3-SAT in subexponential time. A good expansion adds pages for the exponential time hypothesis, the SAT-to-network reduction that controls treewidth and the bookkeeping of treewidth under the reduction.

## Depends on

- [Exact Bayesian-network inference is NP-hard](../../probabilistic-graphical-models/exact-bayesian-network-inference-is-np-hard.md)
- [Induced width of an ordering](../../probabilistic-graphical-models/induced-width-of-an-ordering.md)
- [Tree-decomposition](../../../../GraphTheory/planar-graphs-and-minors/tree-width/tree-decomposition.md)

## Proof depends on

- [Exact Bayesian-network inference is NP-hard](../../probabilistic-graphical-models/exact-bayesian-network-inference-is-np-hard.md)
- [Tree-decomposition](../../../../GraphTheory/planar-graphs-and-minors/tree-width/tree-decomposition.md)
- [Induced width of an ordering](../../probabilistic-graphical-models/induced-width-of-an-ordering.md)

## Sources

- J. H. P. Kwisthout, H. L. Bodlaender, L. C. van der Gaag, *The necessity of bounded treewidth for efficient inference in Bayesian networks*, Proceedings of ECAI 2010, Frontiers in Artificial Intelligence and Applications 215, IOS Press, pp. 237-242, 2010. Main theorem (Section 3). <https://doi.org/10.3233/978-1-60750-606-5-237>
- V. Chandrasekaran, N. Srebro, P. Harsha, *Complexity of inference in graphical models*, Proceedings of UAI 2008, 2008 (arXiv:1206.3240v1). Sections 3-4 (treewidth lower bounds via grid minors). <https://arxiv.org/abs/1206.3240v1>
