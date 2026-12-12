# Multi-state sum condition for perfect phylogeny mixtures

Let $C$ be a finite set of characters, let the state set be $\{0,\dots,k-1\}$ with $k\ge 1$, and let $S$ be a set of samples. A real-valued tensor $F=[f_{p,(c,i)}]$ satisfies

$$
\sum_{i=0}^{k-1} f_{p,(c,i)}=1
$$

for every sample $p\in S$ and character $c\in C$; no coordinatewise nonnegativity hypothesis on $F$ is required.

Let $T$ be a complete perfect phylogeny tree: a rooted tree whose non-root vertices are the character–state pairs $(c,i)$ with $i\ne 0$, each appearing once. For a non-root vertex $v(c,i)$, let $D_{(c,i)}$ be the states of character $c$ descending from $(c,i)$ and set

$$
f^+_p(v(c,i))=\sum_{l\in D_{(c,i)}} f_{p,(c,l)}.
$$

For the root $v(*,0)$, set $f^+_p(v(*,0))=1$. Write $\delta(v)$ for the children of a vertex $v$.

The tree $T$ *generates* $F$ when there is a nonnegative usage matrix $U$, with every row summing to one, such that the frequency of each character state is the total usage of the vertices carrying that state.

**Theorem (multi-state sum condition).** The tree $T$ generates $F$ if and only if, for every sample $p$ and every vertex $v$ of $T$,

$$
\sum_{w\in\delta(v)} f^+_p(w)\le f^+_p(v).
$$

Equivalently, $f^+_p(v)-\sum_{w\in\delta(v)}f^+_p(w)\ge 0$ at every vertex, including the root.

## Remarks

The source's claims beyond the statement above are formalized separately: the [ancestry-graph characterization](../generates-iff-threaded.md), the [cladistic characterization](../generates-and-consistent-with-iff.md), and the two parts of NP-completeness, [membership in NP](../two-state-two-sample-dec-mem-np.md) and [SUBSET SUM hardness](../subset-sum-dec-poly-many-one-red-two-sta.md).

## Sources

- Mohammed El-Kebir, Gryte Satas, Layla Oesper and Benjamin J. Raphael, "Multi-State Perfect Phylogeny Mixture Deconvolution and Applications to Cancer Sequencing", arXiv:1604.02605 (2016), Section 3.2, Theorem 1, <https://doi.org/10.48550/arXiv.1604.02605>.
