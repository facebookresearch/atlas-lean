# Lamport's hyperplane method for loop parallelization

If an integer normal vector $\vec{\pi} \in \mathbb{Z}^d$ has strictly positive inner product with every loop-carried dependence distance vector of a $d$-deep loop nest, then all iterations lying on each affine hyperplane $\vec{\pi} \cdot \vec{i} = t$ are mutually independent and can execute in parallel.

Consider a perfectly nested $d$-deep [affine loop nest](affine-loop-nests-and-iteration-domains.md) with finite iteration domain $\mathcal{D} \subset \mathbb{Z}^d$ and nonempty set $\mathcal{V} \subset \mathbb{Z}^d$ of *loop-carried* [dependence distance vectors](array-data-dependence-and-distance-vectors.md) (so every $\vec{d} \in \mathcal{V}$ satisfies $\vec{d} \succ_{\mathrm{lex}} \vec{0}$, excluding $\vec{d} = \vec{0}$).

**Theorem (Lamport's Hyperplane Theorem).** Suppose $\vec{\pi} \in \mathbb{Z}^d$ satisfies

$$
\vec{\pi} \cdot \vec{d} > 0 \qquad \text{for every } \vec{d} \in \mathcal{V}.
$$

Then:

1. **Wavefront execution validity.** Scheduling each iteration $\vec{i} \in \mathcal{D}$ at logical time step $t(\vec{i}) = \vec{\pi} \cdot \vec{i} \in \mathbb{Z}$ satisfies $t(\vec{i}) < t(\vec{j})$ for every loop-carried dependent pair $(\vec{i}, \vec{j})$.
2. **Intra-hyperplane parallelism.** For every fixed $t \in \mathbb{Z}$, no two distinct iterations $\vec{i}, \vec{j}$ in the slice $H_t = \{x \in \mathcal{D} : \vec{\pi} \cdot x = t\}$ have a data dependence between them; hence all iterations in $H_t$ may execute concurrently without synchronization within step $t$.
3. **Unimodular realization.** If $\gcd(\pi_1, \dots, \pi_d) = 1$, then $\vec{\pi}^\top$ extends to the first row of a [unimodular matrix](unimodular-loop-transformations-and-legality.md) $U \in \mathrm{GL}_d(\mathbb{Z})$ whose transformed outer loop indexes the wavefronts $t$ sequentially while all $d - 1$ inner loops execute as parallel `DOALL` loops.

## Proof sketch

If $(\vec{i}, \vec{j})$ is a loop-carried dependent pair, then $\vec{d} = \vec{j} - \vec{i} \in \mathcal{V}$, so $t(\vec{j}) - t(\vec{i}) = \vec{\pi} \cdot \vec{d} > 0$, proving (1). Consequently, two distinct iterations with $t(\vec{i}) = t(\vec{j}) = t$ cannot satisfy $\vec{j} - \vec{i} \in \mathcal{V}$ or $\vec{i} - \vec{j} \in \mathcal{V}$, proving (2). For (3), a primitive integer vector $\vec{\pi} \in \mathbb{Z}^d$ ($\gcd(\pi_1, \dots, \pi_d) = 1$) completes to a unimodular matrix $U \in \mathrm{GL}_d(\mathbb{Z})$ via the extended Euclidean algorithm (Smith normal form); every transformed dependence vector $U\vec{d}$ has strictly positive first component $\vec{\pi} \cdot \vec{d} > 0$, so every loop-carried dependence is carried solely by the new outermost loop, leaving all $d - 1$ inner loops dependence-free.

## Depends on

- [Array data dependence, dependence polyhedra, and distance vectors](array-data-dependence-and-distance-vectors.md)
- [Unimodular loop transformations and legality criterion](unimodular-loop-transformations-and-legality.md)

## Proof depends on

- [Array data dependence, dependence polyhedra, and distance vectors](array-data-dependence-and-distance-vectors.md)
- [Unimodular loop transformations and legality criterion](unimodular-loop-transformations-and-legality.md)

## Sources

- L. Lamport, "The Parallel Execution of DO Loops", *Communications of the ACM* 17(2):83–93, 1974, [doi:10.1145/360827.360844](https://doi.org/10.1145/360827.360844), Section I, subsection "The Hyperplane Theorem" (the unnumbered Hyperplane Concurrency Theorem, with rule (C2) as the sufficient condition).
- M. E. Wolf and M. S. Lam, "A Loop Transformation Theory and an Algorithm to Maximize Parallelism", *IEEE Transactions on Parallel and Distributed Systems* 2(4):452–471, 1991, [doi:10.1109/71.97902](https://doi.org/10.1109/71.97902), Section IV.
