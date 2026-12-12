# Marx's theorem: submodular width characterizes fixed-parameter tractable conjunctive queries

Assuming the Exponential Time Hypothesis (ETH), bounded *submodular width* is the exact structural boundary separating fixed-parameter tractable classes of conjunctive queries (and binary/arbitrary-arity CSPs) from intractable ones.

**Theorem (Marx, 2013).** Let $\mathcal{H}$ be any recursively enumerable class of hypergraphs (representing relational schemas of Boolean conjunctive queries or finite-domain constraint satisfaction instances of unbounded arity).

1. (**Tractability**) If $\mathcal{H}$ has bounded submodular width $\mathrm{subw}(\mathcal{H}) \le c$, then evaluating Boolean conjunctive queries (and deciding CSPs) whose hypergraphs belong to $\mathcal{H}$ is fixed-parameter tractable parameterized by query size $|H|$ (running in time $f(|H|) \cdot |D|^{O(c)}$ for a computable function $f$, where $|D|$ is the database size).
2. (**Conditional intractability**) Conversely, if $\mathcal{H}$ has unbounded submodular width, then Boolean conjunctive query evaluation on $\mathcal{H}$ is not fixed-parameter tractable—in fact, cannot be solved in time $f(|H|) \cdot |D|^{o(\mathrm{subw}(H)^{1/4})}$ for any function $f$—assuming the Exponential Time Hypothesis (ETH).

## Depends on

- [Conjunctive queries of bounded fractional hypertree width have polynomial-delay evaluation](bounded-fhw-cqs-have-polynomial-delay-evaluation.md)
- [Conjunctive queries of bounded treewidth are evaluable in polynomial time](bounded-treewidth-cqs-are-evaluable-in-polynomial-time.md)

## Proof depends on

- [Conjunctive queries of bounded fractional hypertree width have polynomial-delay evaluation](bounded-fhw-cqs-have-polynomial-delay-evaluation.md)

## Expansion

Define monotone edge-dominated submodular functions $f : 2^{V(H)} \to \mathbb{R}_{\ge 0}$ on a hypergraph $H$ and its submodular width $\mathrm{subw}(H) = \sup_f \min_{(T, B)} \max_{t \in T} f(B_t)$ (minimax over tree decompositions vs. edge-dominated submodular functions). Prove both directions: (1) (**Algorithm**) Given bounded $\mathrm{subw}(H) \le c$, decompose the database relation tuples by degree-thresholding into a bounded number $f(|H|)$ of sub-instances, each admitting a tree decomposition of bounded fractional edge-cover width $\le O(c)$ (via minimax duality / Farkas's lemma), and solve each sub-instance by Yannakakis / fractional-hypertree-width join algorithms; (2) (**Hardness**) From unbounded submodular width, construct a large-width submodular witness $f$, extract an embedded high-treewidth concurrent-flow / routing grid inside $H$, and reduce $k$-Clique / Partitioned Subgraph Isomorphism to $\mathrm{CQ}(\mathcal{H})$ to rule out FPT algorithms under ETH.

## Sources

- D. Marx, "Tractable hypergraph properties for constraint satisfaction and conjunctive queries", *Journal of the ACM* 60(6) (2013), Article 42 (conference version: *STOC 2010*, 735–744).
