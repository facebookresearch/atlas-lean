# Helfgott–Seress quasipolynomial diameter bound for $A_n$ and $S_n$

There exists an absolute constant $C > 0$ such that for every integer $n \ge 3$, the alternating group $A_n$ and symmetric group $S_n$ satisfy $\mathrm{diam}(G) \le \exp\bigl(C (\log n)^4 \max(1, \log \log n)\bigr)$.

There exists an absolute constant $C > 0$ such that for every integer $n \ge 3$ and $G \in \{A_n, S_n\}$, the worst-case Cayley diameter satisfies

$$\mathrm{diam}(G) \le \exp\!\left(C (\log n)^4 \max(1, \log \log n)\right),$$

where $\log$ is the natural logarithm (so $\log n \ge \log 3 > 1$ and $\max(1, \log \log n) \ge 1$ for every $n \ge 3$, with $\max(1, \log \log n) = \log \log n$ for $n \ge 16$). This quasipolynomial bound holds uniformly over all generating sets and breaks the $\exp(\sqrt{n \ln n})$ element-order barrier of Babai and Seress (1988).

## Depends on

- [Worst-case Cayley diameter of a finite group](worst-case-diameter-of-a-finite-group.md)
- [Alternating group on a finite set](../../permutation-groups/symmetric-groups/alternating-group.md)

## Proof depends on

- [Worst-case Cayley diameter of a finite group](worst-case-diameter-of-a-finite-group.md)
- [Alternating group on a finite set](../../permutation-groups/symmetric-groups/alternating-group.md)
- [The alternating group on a finite set with at least five elements is simple](../../permutation-groups/symmetric-groups/alternating-group-simple.md)
- [Babai–Seress reduction of transitive permutation group diameter to alternating factors](babai-seress-transitive-diameter-reduction.md)

## Expansion

Decompose the Helfgott–Seress proof into: (1) descent of generating subsets $A \subseteq S_n$ to elements of small support via orbit-stabilizer intersections and Pyber's small-base/split-set combinatorics, (2) growth of product sets $A^k$ inside $S_n$ showing that either $|A^3|$ grows by a quasipolynomial factor or $A$ concentrates on cosets of a subgroup with large pointwise stabilizer, (3) Babai's splitting lemma on primitive permutation actions to force $2$-transitivity and giant alternating subgroups on small blocks (using Babai–Seress Theorem 1.4 inside the induction), and (4) reaching a $3$-cycle (or element of support $O(\log n)$) in $\exp(O((\log n)^4 \log \log n))$ steps and generating all of $A_n$ or $S_n$.

## Sources

- H. A. Helfgott and Á. Seress, *On the diameter of permutation groups*, Ann. of Math. 179(2) (2014), 611–658, Main Theorem, [DOI: 10.4007/annals.2014.179.2.4](https://doi.org/10.4007/annals.2014.179.2.4).
