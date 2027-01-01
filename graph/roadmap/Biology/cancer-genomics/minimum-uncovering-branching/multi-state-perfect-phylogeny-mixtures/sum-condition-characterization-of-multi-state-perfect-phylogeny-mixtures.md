# Multi-state sum condition for perfect phylogeny mixtures

Let $C$ be a finite, possibly empty set of characters, let the state set be $\{0,\dots,k-1\}$ with $k\ge 1$, and let $S$ be an arbitrary, possibly empty or infinite set of samples. A real-valued tensor $F=[f_{p,(c,i)}]$ satisfies

$$
\sum_{i=0}^{k-1} f_{p,(c,i)}=1
$$

for every sample $p\in S$ and character $c\in C$; no coordinatewise nonnegativity hypothesis on $F$ is required.

Let $T$ be a complete perfect phylogeny tree: a rooted tree whose non-root vertices are the character–state pairs $(c,i)$ with $i\ne 0$, each appearing once. At the root every character has state $0$. At a vertex $v(d,j)$, character $d$ has state $j$ and every other character has its state at the parent of $v(d,j)$. If $C$ is empty or $k=1$, $T$ consists only of its root.

For every character $c$ and state $i$, including $i=0$, let $T_{(c,i)}$ be the set of vertices at which character $c$ has state $i$. For a non-root vertex $v(c,i)$, let $D_{(c,i)}$ be the set of states $j$ of character $c$ whose vertex $v(c,j)$ lies in the subtree rooted at $v(c,i)$; in particular, $i\in D_{(c,i)}$. Set

$$
f^+_p(v(c,i))=\sum_{l\in D_{(c,i)}} f_{p,(c,l)}.
$$

For the root $v(*,0)$, set $f^+_p(v(*,0))=1$. Write $\delta(v)$ for the children of a vertex $v$.

The tree $T$ *generates* $F$ when there is a nonnegative usage matrix $U=[u_{p,v}]$, indexed by samples $p$ and vertices $v$ of $T$, with every row summing to one, such that

$$
f_{p,(c,i)}=\sum_{v\in T_{(c,i)}}u_{p,v}
$$

for every sample, character and state, including the root state $i=0$.

**Theorem (multi-state sum condition).** The tree $T$ generates $F$ if and only if, for every sample $p$ and every vertex $v$ of $T$,

$$
\sum_{w\in\delta(v)} f^+_p(w)\le f^+_p(v).
$$

Equivalently, $f^+_p(v)-\sum_{w\in\delta(v)}f^+_p(w)\ge 0$ at every vertex, including the root.

## Remarks

Related results address uniqueness, ancestry labels, two-state complexity and the cladistic restriction.

- [Lemma 1, uniqueness](../eq-usage-of-generated-by.md): when there is at least one character, the usage matrix of a generated tensor is unique (Section 3.2, Lemma 1).
- [Theorem 2 (ancestry-graph characterization)](../generates-iff-threaded.md): generation is equivalent to being a threaded spanning tree of the multi-state ancestry graph that satisfies the sum condition, with every edge label fixed to the descendant set determined by $T$; freely chosen labels do not give the converse (Section 3.2, Theorem 2).
- For two states and two samples, the decision problem is [in NP](../two-state-two-sample-dec-mem-np.md) and has [a polynomial-time reduction from SUBSET SUM](../subset-sum-dec-poly-many-one-red-two-sta.md) (Section 3.2, Theorem 3).
- [Proposition 2 (cladistic case)](../generates-and-consistent-with-iff.md): the same characterization for trees that are consistent with given state trees (Section 3.3, Proposition 2).

## Expansion

In the two-state case $D_{(c,1)}=\{1\}$ and the condition reduces to the classical sum condition: a mutation's frequency must be at least the total frequency of its children. With more states, the cells "in state $i$ or a descendant state" are what a clone's subtree contributes, so cumulative frequencies replace raw frequencies.

## Sources

- Mohammed El-Kebir, Gryte Satas, Layla Oesper and Benjamin J. Raphael, "Multi-State Perfect Phylogeny Mixture Deconvolution and Applications to Cancer Sequencing", arXiv:1604.02605 (2016), Sections 3.2–3.3, <https://doi.org/10.48550/arXiv.1604.02605>.
