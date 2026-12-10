# Ambient Čech complex of a point set in Euclidean space

For a subset $P \subset \mathbb{R}^d$ and radius $r \ge 0$, the ambient Čech complex $\check{C}^{\mathrm{amb}}_r(P)$ is the nerve of the family of closed Euclidean $r$-balls in $\mathbb{R}^d$ centered at the points of $P$, testing common intersections in the ambient space $\mathbb{R}^d$ rather than inside $P$.

Let $P \subset \mathbb{R}^d$ ($d \ge 1$) be a nonempty subset (typically finite) and let $r \ge 0$. For each $p \in P$, let $\bar{B}_{\mathbb{R}^d}(p, r) = \{z \in \mathbb{R}^d : \|z - p\|_2 \le r\}$ be the closed Euclidean ball of radius $r$ in $\mathbb{R}^d$. The *ambient Čech complex* $\check{C}^{\mathrm{amb}}_r(P)$ is the [nerve](../simplicial-complexes-from-point-clouds/nerve.md) of the family $(\bar{B}_{\mathbb{R}^d}(p, r))_{p \in P}$ viewed as subsets of $\mathbb{R}^d$: a nonempty finite subset $\sigma \subseteq P$ spans a simplex of $\check{C}^{\mathrm{amb}}_r(P)$ if and only if

$$\bigcap_{p \in \sigma} \bar{B}_{\mathbb{R}^d}(p, r) \ne \emptyset$$

in $\mathbb{R}^d$ (equivalently, the smallest enclosing Euclidean ball of $\sigma$ in $\mathbb{R}^d$ has radius at most $r$). As $r$ increases, $\{\check{C}^{\mathrm{amb}}_r(P)\}_{r \ge 0}$ forms a nested filtration. In contrast to the intrinsic [Čech complex](../simplicial-complexes-from-point-clouds/cech-complex.md) (which requires a witness point inside $P$ itself), for finite $P$ the ambient Čech complex captures the homotopy type of the Euclidean offset $\bigcup_{p \in P} \bar{B}_{\mathbb{R}^d}(p, r)$ (for example, two points at distance $R$ share an ambient Čech edge at radius $r = R/2$, whereas an intrinsic Čech edge appears only at $r = R$).

## Depends on

- [Nerve of a family of sets](../simplicial-complexes-from-point-clouds/nerve.md)
- [Čech complex](../simplicial-complexes-from-point-clouds/cech-complex.md)

## Proof depends on

- [Nerve of a family of sets](../simplicial-complexes-from-point-clouds/nerve.md)

## Sources

- H. Edelsbrunner and J. L. Harer, [*Computational Topology: An Introduction*](https://doi.org/10.1090/mbk/069), American Mathematical Society, 2010, Chapter III, §III.2 (Čech Complexes, pp. 59–61).
- U. Bauer and H. Edelsbrunner, [The Morse theory of Čech and Delaunay complexes](https://doi.org/10.1090/tran/6991), *Transactions of the American Mathematical Society* 369 (2017), 3741–3762, §2.
