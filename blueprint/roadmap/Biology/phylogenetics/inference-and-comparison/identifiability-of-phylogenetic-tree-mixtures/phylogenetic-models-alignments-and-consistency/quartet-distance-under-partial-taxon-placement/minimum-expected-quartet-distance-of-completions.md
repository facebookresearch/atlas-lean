# Minimum expected quartet distance of completions

This page asks how small the expected quartet distance between two random completions of a partially labelled phylogenetic tree can be, over all trees with $n$ leaves and all sets of $k$ pinned leaves. It also asks which sets of pinned leaves reach that minimum.

**Setting.** A phylogenetic tree $T$ of order $n$ is an unrooted tree with $n$ leaves whose internal vertices have degree 3, and $\mathcal{L}(T)$ is its set of leaves. A labelling assigns the taxa $[n]=\{1,\dots,n\}$ bijectively to the leaves. A labelled tree displays exactly $\binom n4$ quartets $[ab|cd]$, which are the induced topologies on the four-taxon sets. We write $[ab|cd]$ when an edge separates $\{a,b\}$ from $\{c,d\}$. The **quartet distance** $qd(T_1,T_2)$ of two labelled trees is $\binom n4$ minus the number of quartets displayed by both.

Removing an edge of $T$ leaves two components, and the leaf set of either component is the leaf set of one *side* of the edge. An edge is *internal* when neither of its ends is a leaf, and *pendant* when one end is a leaf. A *caterpillar* is a tree with exactly two internal vertices that are each adjacent to two leaves.

**Partial information.** Fix $S\subseteq\mathcal{L}(T)$ with $|S| = k = \alpha n$ and a labelling $T(S)$ of $S$ by the taxa $[k]$, which are the *pinned* taxa. Here $\alpha\in[0,1]$ is a fixed rational and $\alpha n$ is an integer. The leaves in $\mathcal{L}(T)\setminus S$ are *free*. A *completion* places the remaining $n-k$ taxa on $\mathcal{L}(T)\setminus S$. Let $X_{T(S)} = qd(T_1,T_2)$ for two independent uniform completions, and let

$$minexp(n,\alpha) = \min_{T}\min_{|S| = \alpha n}\mathbb{E}[X_{T(S)}],$$

where $T$ runs over the trees of order $n$. In particular, $minexp(n,k/n)$ is the minimum over trees of order $n$ and sets of $k$ leaves. The term $o(1)$ tends to $0$ as $n\to\infty$ with $\alpha$ fixed.

For pinned taxa $a,b\in[k]$, $p_{a,b}$ is the fraction of pairs of free leaves that would separate $a$ from $b$ in the induced quartet. This means that when two free taxa $x,y$ are placed on the pair, $a$ and $b$ are not on the same side of the quartet on $\{a,b,x,y\}$. For pinned taxa $a,b,c\in[k]$, $p_{ab|c}$ is the fraction of free leaves $x$ inducing $[ab|cx]$, so $p_{ab|c}+p_{ac|b}+p_{bc|a}=1$. The two *penalty terms* of $T(S)$ are

$$\tbinom{n-k}{2}\sum_{\{a,b\}\subseteq[k]}\bigl(2p_{a,b} - \tfrac32p_{a,b}^2\bigr) \quad\text{and}\quad 2(n-k)\sum_{\{a,b,c\}\subseteq[k]}\bigl(p_{ab|c}p_{ac|b} + p_{ab|c}p_{bc|a} + p_{ac|b}p_{bc|a}\bigr),$$

which are the last two terms of the formula on [Exact expected quartet distance of completions](exact-expected-quartet-distance-of-completions.md).

**Theorem.** For every $1\le k\le n-1$, $minexp(n,k/n) = \frac23\binom{n-k}{4} + \frac23 k\binom{n-k}{3}$. It is attained when $S$ is the leaf set of one side of an edge of $T$. This is an internal edge when $2\le k\le n-2$, and a tree with such an edge exists, for example a caterpillar. It is a pendant edge when $k = 1$ or $k = n-1$. In these cases no internal edge has a side of size $k$, but both penalty terms vanish. For $k = 1$ the sums are empty. For $k = n-1$ the factor $\binom{n-k}{2}$ is $0$, and the single free leaf makes every $p_{ab|c}$ equal to $0$ or $1$. Hence

$$minexp(n,\alpha) = \Bigl(\tfrac23(1-\alpha)^4 + \tfrac83\alpha(1-\alpha)^3\Bigr)\tbinom n4\,(1+o(1)), \qquad minexp(n,\tfrac12) = \tfrac{5}{24}\tbinom n4(1+o(1)).$$

## Depends on

- [Four-taxon subsets](../../../../splits-and-quartets/quartet-support-and-determination-of-trees-by-qu/quartets.md)
- [Exact expected quartet distance of completions](exact-expected-quartet-distance-of-completions.md)

## Proof depends on

- [Exact expected quartet distance of completions](exact-expected-quartet-distance-of-completions.md)

## Proof sketch

By [Exact expected quartet distance of completions](exact-expected-quartet-distance-of-completions.md), $\mathbb{E}[X_{T(S)}]$ is $\frac23\binom{n-k}{4} + \frac23 k\binom{n-k}{3}$ plus the two penalty terms. Both penalties are non-negative. They vanish exactly when every $p_{a,b}=0$ and every triple has one of its $p_{ab|c}$ equal to 1. This happens when $S$ hangs off one internal edge, because then the pinned taxa always sit together on one side of every quartet that involves free taxa.

## Sources

- Sagi Snir, Osnat Weissberg and Raphael Yuster, "On the quartet distance given partial information", *Journal of Graph Theory* 100 (2022), 252–269, <https://doi.org/10.1002/jgt.22776>. Preprint version: arXiv:2111.13101 (2021), Theorem 2.2 and Section 3.2, <https://doi.org/10.48550/arXiv.2111.13101>.
