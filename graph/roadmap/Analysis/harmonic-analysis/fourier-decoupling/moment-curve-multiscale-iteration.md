# Multiscale iteration for moment-curve decoupling

Fix an integer $n\ge3$, and let $p<n(n+1)$ be sufficiently close to $n(n+1)$. Assume that for every integer $m$ with $2\le m<n$ and every $\varepsilon>0$, the [decoupling constant](moment-curve-extension-decoupling-constant.md) satisfies $V_{m(m+1),m}(\delta)\lesssim_\varepsilon\delta^{-\varepsilon}$ for $0<\delta\le1$ with $\delta^{-1}$ an integer. Fix an integer $K\ge2n!$ and the separated intervals used to define the [multiscale quantity $D_t$](moment-curve-weighted-multiscale-quantity.md) and the [averaged quantity $A_p$](moment-curve-averaged-decoupling-quantity.md).

In the estimate below use $E=100n$ in $D_p$ and in every $D_2$ entering $A_p$, as in $V_{p,n}$.

For every $W>0$, there exist a finite index set $\mathcal I$ and positive real numbers $b_\alpha,\gamma_\alpha$, $\alpha\in\mathcal I$, such that

$$
\sum_{\alpha\in\mathcal I}\gamma_\alpha<1,
\qquad
\sum_{\alpha\in\mathcal I}b_\alpha\gamma_\alpha>W.
$$

For $u>0$, use the equal subdivisions of each $I_i$ at lengths $\delta^u$, $\delta^{ub_\alpha}$ ($\alpha\in\mathcal I$) and $\delta$, and at the finitely many other lengths $\delta^q$ through which the iteration behind the estimate passes (Theorem 8.14 of the source). Call $0<\delta\le1$ admissible when these subdivisions exist and are compatible: at each length $\delta^q$ the count $1/(K\delta^q)$ is a positive integer, and every coarser piece is a union of whole pieces at each finer scale. So the pieces start at the left endpoint of $I_i$, the ratio $\delta^{q-q'}$ is an integer for any two of the exponents $q<q'$, and no number of pieces is rounded. At length $\delta$ use the restriction to $I_i$ of the partition defining $V_{p,n}(\delta)$.

The balls come from one [tree of covers](moment-curve-averaged-decoupling-quantity.md) for each ball $B^n$ of radius $\delta^{-n}$, fixed before $g$. Its radii are the distinct ball radii of the iteration in decreasing order, among them $\delta^{-n}$, $\delta^{-u}$ and all $\delta^{-ub_\alpha}$, and an admissible $\delta$ also has to make each of them at most half the one before. Each $A_p$ is the average over the descendants at its scale in this tree, with the weights of their paths. For other $\delta$ a convention for the partitions would have to be chosen and justified.

For every sufficiently small $u>0$, with the smallness depending only on $W$, every admissible $0<\delta\le1$, every ball $B^n\subset\mathbb R^n$ of radius $\delta^{-n}$, and every complex-valued $g\in L^1([0,1])$, one has

$$
A_p(u,B^n,u)
\lesssim_{\varepsilon,K,W}
\delta^{-\varepsilon}
V_{p,n}(\delta)^{1-\sum_{\alpha\in\mathcal I}\gamma_\alpha}
D_p(1,B^n)^{1-\sum_{\alpha\in\mathcal I}\gamma_\alpha}
\prod_{\alpha\in\mathcal I}
A_p(ub_\alpha,B^n,ub_\alpha)^{\gamma_\alpha},
\qquad \varepsilon>0.
$$

The implicit constant depends only on $\varepsilon$, $K$, $W$, $n$ and $p$.

## Depends on

- [Extension operator for the moment curve](moment-curve-extension-operator.md)
- [Moment-curve extension decoupling constant](moment-curve-extension-decoupling-constant.md)
- [Weighted multiscale decoupling quantity for moment-curve interval families](moment-curve-weighted-multiscale-quantity.md)
- [Averaged decoupling quantity for the moment curve](moment-curve-averaged-decoupling-quantity.md)
- [The $\ell^2$ decoupling constant for a frequency neighborhood](l2-decoupling-constant.md)

## Proof depends on

- [Orthogonality decoupling for moment-curve intervals](moment-curve-l2-orthogonality.md)
- [Lower-dimensional decoupling for moment-curve arcs](moment-curve-lower-dimensional-decoupling.md)
- [Bourgain–Demeter $\ell^2$ decoupling theorem for the paraboloid](bourgain-demeter-paraboloid-decoupling.md)
- [Finiteness of the Brascamp–Lieb constant for orthogonal projections](brascamp-lieb-finiteness-for-orthogonal-projections.md)

## Expansion

- The finiteness of the Brascamp–Lieb quantity for orthogonal projections has the page [Finiteness of the Brascamp–Lieb constant for orthogonal projections](brascamp-lieb-finiteness-for-orthogonal-projections.md) (BDG, Section 6, Theorem 6.1).
- Prove that under that condition, $m$ families of plates in a ball of radius $4R$, whose $k$ short axes of length $R^{1/2}$ span $V_j$ and whose other axes have length $R$, satisfy the multilinear Kakeya inequality of Proposition 6.2 (BDG, Section 6, Proposition 6.2).
- Prove that $M_n$ families of such plates, oriented along the spaces $V_k(t)$ with $t\in I_j$, satisfy the multilinear Kakeya inequality of Theorem 6.5 with loss $R^\varepsilon$ (BDG, Section 6, Theorem 6.5).
- Prove that for $1\le k\le n-1$ and $p\ge2n$, the average over a [local cover](moment-curve-averaged-decoupling-quantity.md) of a ball of radius $\rho^{-(k+1)}$ by balls of radius $\rho^{-k}$, for pieces of length $\rho$ on an admissible grid, satisfies the ball-inflation inequality of Theorem 6.6 with loss $\rho^{-\varepsilon}$ (BDG, Section 6, Theorem 6.6).
- Prove the substitute for $k=n$, without loss: for $p\ge2$, a ball $B$ of radius $R$ and a [local cover](moment-curve-averaged-decoupling-quantity.md) of $B$ by balls $\Delta$ of radius $r$ with $0<r\le R/2$, the average over the cover of the $p$-th power of the geometric mean over $i$ of the $\ell^2$ sums of $\|E_{J}^{(n)}g\|_{L^p_\sharp(w_\Delta)}$, $J\subset I_i$, is bounded by a constant times the same expression with $w_B$ in place of $w_\Delta$, for pieces $J$ of any one length. This rests on $\sum_\Delta w_\Delta\lesssim w_B$ and on the inequalities of Hölder and Minkowski (BDG, Section 6, (17), p. 647).
- Record the finite lists of interval lengths and ball radii that the inflation factors $(j+1)/j$, $1\le j<n$, and the lower-dimensional steps produce. Check the grid condition at every subdivision, and keep the weights of the paths through each nested average (BDG, Section 8.3, p. 673).
- Follow the exponents through the finite products of Theorem 8.14: one stage gives multipliers $b_j$ and weights $\gamma_j$, $j\ge0$, with $\sum_jb_j\gamma_j=\omega_1$, and $S$ stages with $0\le j\le N$ give the index set $\mathcal I=\{0,\dots,N\}^S$ with $b_\alpha=\prod_{l=1}^Sb_{\alpha_l}$, $\gamma_\alpha=\prod_{l=1}^S\gamma_{\alpha_l}$ and $\sum_\alpha b_\alpha\gamma_\alpha=\bigl(\sum_{j=0}^Nb_j\gamma_j\bigr)^S$ (BDG, Section 8.3, pp. 674–675).
- Prove that $\omega_1>1$ when $p/n$ is just below $n+1$ (BDG, Section 10, Theorem 10.1, p. 679). Then $\sum_{j=0}^Nb_j\gamma_j>1$ for some finite $N$, and a large $S$ makes $\sum_\alpha b_\alpha\gamma_\alpha$ exceed $W$.

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, §1, p. 634 (weight) and p. 635 (interval sums after Theorem 1.2); §2, pp. 635–636 (notation); §3, p. 637 and §7, Remark 7.4, pp. 649–650 (weight exponent and $V_{p,n}$); §8, Lemma 8.1, p. 654 (subdivisions), pp. 656–657 (definitions and Theorem 8.3, (25)), p. 665 (comparison at scale $\delta$ in (50)), p. 673 (inflation factors) and pp. 674–675 (lower-dimensional hypothesis (72) and Theorem 8.14); §6, pp. 643–644 (Theorem 6.6) and p. 647 ((17)); §10, p. 679 (Theorem 10.1), [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7). The common grid and the tree of covers are chosen here; the paper gives no rounding rule.
