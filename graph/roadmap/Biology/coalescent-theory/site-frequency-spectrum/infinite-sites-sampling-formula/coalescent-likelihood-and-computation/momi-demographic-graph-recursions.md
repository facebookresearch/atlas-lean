# Expected spectra on demographic graphs by dynamic programming (momi2)

Kamm, Terhorst, Durbin and Song (2020) compute the exact expected infinite-sites joint site-frequency spectrum for populations related by a directed acyclic graph with size changes, exponential growth, population splits and instantaneous admixture pulses. They replace the coalescent by the continuous-time Moran model, which induces the same sampling distribution with a much smaller state space (Section 2.3), and compute expectations by a dynamic program in the spirit of a junction-tree algorithm: conditional likelihoods of the leaf allele counts given ancestral allele counts are lifted along branches by the Moran transition (their Lemma 1), transformed at an admixture pulse (Lemma 2), and combined at a split whose children lie in separate clusters (Lemma 3) or in the same cluster (Lemma 4); Section 3.1 runs the algorithm on a three-population example with one pulse, and Appendix A.2 proves the formulas and the correctness of the algorithm. The same recursion computes rank-one tensor products of the expected spectrum, and hence general linear functionals as sums of these, at the cost of a single entry.

## Expansion

1. Define the infinite-sites mutation sampling model on the demographic graph and relate the mutation-normalized expected spectrum to branch lengths classified by sampled descendant counts. Account for deterministic pulse endpoints if they are retained in the sampling model.
2. Establish equality of the Moran and coalescent allele-count sampling distributions along a branch, distinguishing it from the coupling between symmetric and lookdown Moran constructions used for lifting.
3. Give the three remaining conditional-likelihood updates: the admixture pulse (Lemma 2), a split with two child clusters (Lemma 3), and a split within one cluster, including the hypergeometric pseudoinverse step (Lemma 4). Account for the exchangeability and conditional independence used in their proofs. Specify the full child-before-parent evaluation order, including leaf initialization, lifting to the event, and selection of the appropriate event update.
4. Give the partial-spectrum update (Lemma 5), including its truncated single-population spectrum input and the zero-derived-count factors for the opposite child subtree. Prove by induction on the event tree that the recursion returns the expected spectrum at the root.
5. Prove multilinearity of the recursion in the leaf vectors and derive rank-one spectrum contractions, including the all-ancestral and all-derived corrections, and finite sums of those contractions for general linear functionals.

## Depends on

- [Demographic graph with splits and admixture pulses](momi-demographic-graph.md)
- [The event tree of a demographic graph](momi-event-tree.md)
- [Conditional likelihood at an event-tree cut](momi-event-conditional-likelihood.md)

## Proof depends on

- [Lifting a conditional likelihood along a Moran branch](momi-moran-branch-lifting.md)

## Sources

- J. Kamm, J. Terhorst, R. Durbin and Y. S. Song, Efficiently inferring the demographic history of many populations with allele count data, J. Amer. Statist. Assoc. 115 (2020), 1472–1487, Sections 2.3 and 3 and Appendix A.2. <https://doi.org/10.1080/01621459.2019.1635482>
