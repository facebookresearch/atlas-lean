# Bounds on the maximum expected quartet distance

This page asks how large the expected quartet distance between two random completions of a partially labelled phylogenetic tree can be. The maximum runs over all trees with $n$ leaves and all sets of $\alpha n$ pinned leaves, where the fraction $\alpha$ of pinned taxa is fixed and $n$ grows.

**Setting.** A phylogenetic tree $T$ of order $n$ is an unrooted tree with $n$ leaves whose internal vertices have degree 3, and $\mathcal{L}(T)$ is its set of leaves. A labelling assigns the taxa $[n]=\{1,\dots,n\}$ bijectively to the leaves. A labelled tree displays exactly $\binom n4$ quartets $[ab|cd]$, which are the induced topologies on the four-taxon sets. The **quartet distance** $qd(T_1,T_2)$ of two labelled trees is $\binom n4$ minus the number of quartets displayed by both.

**Partial information.** Fix $S\subseteq\mathcal{L}(T)$ with $|S| = k = \alpha n$ and a labelling $T(S)$ of $S$ by the taxa $[k]$. Here $\alpha\in[0,1]$ is a fixed rational and $\alpha n$ is an integer. A *completion* places the remaining $n-k$ taxa on $\mathcal{L}(T)\setminus S$. Let $X_{T(S)} = qd(T_1,T_2)$ for two independent uniform completions, and let

$$maxexp(n,\alpha) = \max_T\max_{|S|=\alpha n}\mathbb{E}[X_{T(S)}],$$

where $T$ runs over the trees of order $n$. The term $o(n^4)$ is a function $f$ with $f/n^4\to 0$ as $n\to\infty$ with $\alpha$ fixed. The relation $A\gtrsim B$ means $A(1+o(1))\ge B(1+o(1))$.

**Theorem.** For fixed $\alpha\in[0,1]$,

$$\Bigl(\tfrac23 - \tfrac{653\alpha^4 + 414\alpha^3 + 33\alpha^2}{1650}\Bigr)\tbinom n4 + o(n^4) \;\ge\; maxexp(n,\alpha) \;\ge\; \Bigl(\tfrac23 - \tfrac{10\alpha^4 + 32\alpha^3 + 12\alpha^2}{81}\Bigr)\tbinom n4 + o(n^4),$$

so $0.606\binom n4 \gtrsim maxexp(n,\frac12)\gtrsim 0.572\binom n4$. The simpler bound $(\frac23 - \frac23\alpha^4)\binom n4$ on $maxexp(n,\alpha)$ from the exact formula is not tight.

## Depends on

- [Four-taxon subsets](../../../../splits-and-quartets/quartet-support-and-determination-of-trees-by-qu/quartets.md)
- [Exact expected quartet distance of completions](exact-expected-quartet-distance-of-completions.md)

## Proof depends on

- [Exact expected quartet distance of completions](exact-expected-quartet-distance-of-completions.md)

## Proof sketch

The upper bounds for $maxexp$ come from bounding from above, over all trees, the two penalty sums of the exact formula on [Exact expected quartet distance of completions](exact-expected-quartet-distance-of-completions.md). Each term is at most $\frac23$ or $\frac13$ respectively, and the maxima cannot be attained for all pairs and triples simultaneously. The bounds use linear and non-linear optimization.

## Sources

- Sagi Snir, Osnat Weissberg and Raphael Yuster, "On the quartet distance given partial information", *Journal of Graph Theory* 100 (2022), 252–269, <https://doi.org/10.1002/jgt.22776>. Preprint version: arXiv:2111.13101 (2021), Theorem 2.3 and Section 4, <https://doi.org/10.48550/arXiv.2111.13101>.
