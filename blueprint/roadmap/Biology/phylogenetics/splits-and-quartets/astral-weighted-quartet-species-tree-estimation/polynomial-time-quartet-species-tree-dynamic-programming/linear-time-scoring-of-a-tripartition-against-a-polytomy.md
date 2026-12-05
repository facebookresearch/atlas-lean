# Linear-time scoring of a tripartition against a polytomy

Let $L$ be a set of $n$ taxa. A **partition** $M = M_1 \mid M_2 \mid \cdots \mid M_d$ is a collection of $d$ pairwise disjoint nonempty subsets of $L$; each internal node of degree $d$ of an unrooted gene tree defines one (a polytomy when $d \ge 4$). A **tripartition** $T = (A \mid B \mid C)$ is a partition of $L$ with three parts, corresponding to an internal node of a binary species tree. Write

$$a_i = |A \cap M_i|, \qquad b_i = |B \cap M_i|, \qquad c_i = |C \cap M_i| \qquad (i \in [d]).$$

The quartet-intersection score of $T$ and $M$ is

$$\mathrm{QI}(T, M) = \sum_{i \in [d]} \; \sum_{j \in [d]\setminus\{i\}} \; \sum_{k \in [d]\setminus\{i,j\}} \frac{a_i + b_j + c_k - 3}{2}\, a_i b_j c_k ,$$

which counts the quartets $\{x, y, z, u\}$ whose topology is induced in the same way by both nodes: two leaves $x, y$ in one part of $T$ and in one part of $M$, and the other two leaves $z, u$ in the two remaining parts of $T$ and in two further distinct parts of $M$ (with matching roles), so that both $T$ and $M$ induce the topology $xy \mid zu$. Evaluated literally it costs $\Theta(d^3)$.

This corrects the source, which says that QI "computes twice the number of quartet trees that are going to be shared between any two trees if one includes only $T$ and the other includes only $M$" (and Lemma 1 likewise defines QI as "twice the number of quartet tree topologies shared"). For $L = \{1,2,3,4\}$ and $T = M = (\{1,2\} \mid \{3\} \mid \{4\})$ the two one-node trees share the single quartet topology $12 \mid 34$, while the formula gives $\mathrm{QI}(T, M) = \frac{2+1+1-3}{2}\cdot 2\cdot 1\cdot 1 = 1$, not $2$. The factor $\tfrac12$ in $w(T)$ below has a different origin: in binary trees a resolved quartet $xy \mid zu$ is induced at two internal nodes of each tree (the two ends of its internal path, with patterns $x \mid y \mid zu$ and $xy \mid z \mid u$), so a quartet shared by the species tree and a gene tree is counted at two matching node pairs.

**Lemma.** Let $S_a = \sum_i a_i$ and $S_{a,b} = \sum_i a_i b_i$, and define $S_b, S_c, S_{a,c}, S_{b,c}$ analogously. Then

$$\mathrm{QI}(T, M) = \sum_{i \in [d]} \binom{a_i}{2}\Big[(S_b - b_i)(S_c - c_i) - S_{b,c} + b_i c_i\Big] + \sum_{i \in [d]} \binom{b_i}{2}\Big[(S_a - a_i)(S_c - c_i) - S_{a,c} + a_i c_i\Big] + \sum_{i \in [d]} \binom{c_i}{2}\Big[(S_a - a_i)(S_b - b_i) - S_{a,b} + a_i b_i\Big],$$

so $\mathrm{QI}(T, M)$ can be computed in $\Theta(d)$ time.

**Corollary.** Since the degrees of all internal nodes of $k$ gene trees on $n$ leaves sum to $O(nk)$, the weight $w(T) = \sum_{g} \sum_{M \in N(g)} \tfrac12 \mathrm{QI}(T, M)$ of a tripartition against all gene trees is computable in $O(nk)$ time, whether or not the gene trees are binary.

## Expansion

The summand factors as $\frac{a+b+c-3}{2}abc = \binom{a}{2}bc + a\binom{b}{2}c + ab\binom{c}{2}$: a shared quartet takes two leaves from one matched block and one from each of two others. Fixing the block $i$ that contributes the pair from $A$, the remaining factor is $\sum b_j c_k$ over ordered pairs $j \ne k$ with $j, k \ne i$, which equals $(S_b - b_i)(S_c - c_i)$ minus the diagonal $\sum_{j \ne i} b_j c_j = S_{b,c} - b_i c_i$. The six prefix sums take $\Theta(d)$ time, after which each of the three sums is a single pass. This removes the $d^3$ penalty that made earlier implementations slow on gene trees with contracted low-support branches.

## Sources

- C. Zhang, M. Rabiee, E. Sayyari, S. Mirarab, "ASTRAL-III: polynomial time species tree reconstruction from partially resolved gene trees", BMC Bioinformatics 19 (Suppl 6) (2018) 153, Eqs. 3–6, Lemma 1 and Corollary 2, <https://doi.org/10.1186/s12859-018-2129-y>, PMCID PMC5998893.
