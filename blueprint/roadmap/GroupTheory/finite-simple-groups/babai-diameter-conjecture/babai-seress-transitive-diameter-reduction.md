# Babai–Seress reduction of transitive permutation group diameter to alternating factors

Every transitive permutation group $G \le S_n$ ($n \ge 2$) satisfies $\mathrm{diam}(G) \le \exp\bigl(C (\log n)^3\bigr)\, \mathrm{diam}(A_k)$, where $A_k$ is the largest alternating composition factor of $G$.

There exists an absolute constant $C > 0$ such that for every integer $n \ge 2$ and every transitive permutation group $G \le S_n$,

$$\mathrm{diam}(G) \le \exp\!\left(C (\log n)^3\right) \cdot M(G),$$

where $M(G) = \mathrm{diam}(A_k)$ if $A_k$ ($k \ge 5$) is the largest alternating composition factor of $G$, and $M(G) = 1$ if $G$ has no alternating composition factor of degree at least $5$.

In particular, any quasipolynomial (or polynomial) upper bound on $\mathrm{diam}(A_k)$ immediately transfers to a quasipolynomial upper bound on the diameter of every transitive permutation group of degree $n$.

## Depends on

- [Worst-case Cayley diameter of a finite group](worst-case-diameter-of-a-finite-group.md)
- [Alternating group on a finite set](../../permutation-groups/symmetric-groups/alternating-group.md)

## Proof depends on

- [Worst-case Cayley diameter of a finite group](worst-case-diameter-of-a-finite-group.md)
- [Alternating group on a finite set](../../permutation-groups/symmetric-groups/alternating-group.md)
- [The alternating group on a finite set with at least five elements is simple](../../permutation-groups/symmetric-groups/alternating-group-simple.md)

## Expansion

Decompose Babai–Seress (1992, Theorem 1.4) into: (1) block-system reduction from transitive groups to primitive permutation groups via Schreier coset graphs on blocks of imprimitivity, (2) O'Nan–Scott classification of primitive permutation groups of degree $m \le n$ separating affine, twisted wreath, diagonal, product-action, and almost-simple types, (3) bounding diameters of non-alternating simple composition factors of primitive degree at most $n$ by $\exp(O((\log n)^3))$, and (4) subnormal-series and stabilizer-chain induction combining the composition factors into $\exp(O((\log n)^3)) \cdot M(G)$.

## Sources

- L. Babai and Á. Seress, *On the diameter of permutation groups*, European J. Combin. 13(4) (1992), 231–243, Theorem 1.4, [DOI: 10.1016/s0195-6698(05)80029-0](https://doi.org/10.1016/s0195-6698(05)80029-0).
- H. A. Helfgott and Á. Seress, *On the diameter of permutation groups*, Ann. of Math. 179(2) (2014), 611–658, Theorem 1.1, [DOI: 10.4007/annals.2014.179.2.4](https://doi.org/10.4007/annals.2014.179.2.4).
