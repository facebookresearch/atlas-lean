# Unimodular loop transformations and legality criterion

Unimodular integer matrices $U \in \mathrm{GL}_d(\mathbb{Z})$ ($|\det U| = 1$) unify loop interchange, reversal, and skewing as bijections of the integer iteration lattice; a unimodular transformation preserves every loop-carried data dependence if and only if every transformed distance vector remains lexicographically positive.

Consider a perfectly nested $d$-deep [affine loop nest](affine-loop-nests-and-iteration-domains.md) with finite iteration domain $\mathcal{D} \subset \mathbb{Z}^d$ and set of [loop-carried dependence distance vectors](array-data-dependence-and-distance-vectors.md) $\mathcal{V} \subset \mathbb{Z}^d$ (every $\vec{d} \in \mathcal{V}$ satisfies $\vec{d} \succ_{\mathrm{lex}} \vec{0}$). A $d \times d$ integer matrix $U \in \mathbb{Z}^{d \times d}$ is *unimodular* if $\det(U) \in \{+1, -1\}$ (equivalently, $U$ has an integer inverse $U^{-1} \in \mathbb{Z}^{d \times d}$). Transforming the loop nest by $\vec{i}' = U \vec{i}$ executes the transformed iteration domain $\mathcal{D}' = U(\mathcal{D}) \subset \mathbb{Z}^d$ in lexicographic order of $\vec{i}'$.

**Theorem (Banerjee; Wolf and Lam).**

**1. Bijection on $\mathbb{Z}^d$ (no holes).** A linear map $\vec{i} \mapsto U \vec{i}$ ($U \in \mathbb{Z}^{d \times d}$) is a bijection from $\mathbb{Z}^d$ onto $\mathbb{Z}^d$ (so $U(\mathcal{D})$ equals the integer points inside the image polytope with unit stride) if and only if $U$ is unimodular ($|\det U| = 1$).

**2. Legality criterion.** A unimodular transformation $U$ preserves every loop-carried data dependence in $\mathcal{V}$ (for every dependent pair $(\vec{i}, \vec{j})$ with $\vec{j} - \vec{i} = \vec{d} \in \mathcal{V}$, $U\vec{i} \prec_{\mathrm{lex}} U\vec{j}$) if and only if

$$
U \vec{d} \succ_{\mathrm{lex}} \vec{0} \qquad \text{for every } \vec{d} \in \mathcal{V}.
$$

**3. Elementary generators.** Loop interchange (permutation matrices), loop reversal (negating one row), and loop skewing (adding an integer multiple of one row to another) are unimodular, and every unimodular matrix factors into a finite product of these three elementary transformations.

## Proof sketch

For (1), $U \in \mathbb{Z}^{d \times d}$ maps $\mathbb{Z}^d$ surjectively onto $\mathbb{Z}^d$ iff there exists $W \in \mathbb{Z}^{d \times d}$ with $UW = I_d$, which implies $\det(U)\det(W) = 1$ in $\mathbb{Z}$, hence $\det(U) = \pm 1$; conversely, Cramer's rule gives $U^{-1} = (\det U)^{-1}\mathrm{adj}(U) \in \mathbb{Z}^{d \times d}$ when $|\det U| = 1$. For (2), linearity gives $U\vec{j} - U\vec{i} = U(\vec{j} - \vec{i}) = U\vec{d}$, so $U\vec{i} \prec_{\mathrm{lex}} U\vec{j}$ holds iff $U\vec{d} \succ_{\mathrm{lex}} \vec{0}$. For (3), the three elementary integer row operations generate $\mathrm{GL}_d(\mathbb{Z})$ by Hermite/Smith normal form elimination over the Euclidean domain $\mathbb{Z}$.

## Depends on

- [Array data dependence, dependence polyhedra, and distance vectors](array-data-dependence-and-distance-vectors.md)

## Proof depends on

- [Array data dependence, dependence polyhedra, and distance vectors](array-data-dependence-and-distance-vectors.md)

## Sources

- U. Banerjee, "Unimodular Transformations of Double Loops", in *Advances in Languages and Compilers for Parallel Processing*, MIT Press, 1991, pp. 192–219, Section 2.
- M. E. Wolf and M. S. Lam, "A Loop Transformation Theory and an Algorithm to Maximize Parallelism", *IEEE Transactions on Parallel and Distributed Systems* 2(4):452–471, 1991, [doi:10.1109/71.97902](https://doi.org/10.1109/71.97902), Section III, Theorem 3.1.
