# Sharp Riesz bounds for mixing an orthonormal basis with a rank-one phase

Let $(e_j)_{j\ge1}$ be an orthonormal basis in a complex Hilbert space $H$ and $v$ a unit vector. Use inner products linear in the second variable. For $|\lambda|=1$, let $U=I+(\lambda-1)v\langle v,\cdot\rangle$. For any subset $E\subseteq\{1,2,\dots\}$ use the vectors $f_j=Ue_j$ for $j\in E$ and $f_j=e_j$ for $j\notin E$. Put

$$
 p_E=\sum_{j\in E}|\langle e_j,v\rangle|^2,\qquad r_E=|\lambda-1|\sqrt{p_E(1-p_E)}.
$$

For every square-summable scalar sequence $c$ the series $\sum_j c_j f_j$ converges in norm, and one has the sharp bounds

$$
 (1-r_E)\|c\|_2^2\le\left\|\sum_j c_j f_j\right\|^2\le(1+r_E)\|c\|_2^2.
$$

The mixed family is a Riesz basis with respect to $(e_j)$ except precisely when $\lambda=-1$ and $p_E=1/2$. In that case its synthesis map $c\mapsto\sum_j c_j f_j$, from $\ell^2$ to $H$, has a one-dimensional kernel and a closed range of codimension one. Moreover, let $d=\inf_E |p_E-1/2|$. The optimal lower and upper squared bounds that hold simultaneously for all choices of $E$ are $1\mp|\lambda-1|\sqrt{1/4-d^2}$, respectively. The infimum defining $d$ is attained. In particular, if every choice gives a basis, the lower bound is uniformly positive over all choices.

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Riesz basis of a Hilbert space](is-riesz-basis.md)
- [Bessel sequences and analysis–synthesis operators](../../harmonic-analysis/gabor-frames/bessel-sequence-and-analysis-synthesis-operators.md): the synthesis map $c\mapsto\sum_jc_jf_j$ of the family $(f_j)$.

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [For a unit vector $v$ and $|\lambda|=1$, the rank-one phase $x\mapsto x+(\lambda-1)\langle v,x\rangle v$ is unitary](../../operator-theory/spectral-theory/spectrum-of-rank-one-operators/rank-one-phase-on-a-unit-vector-is-unitary.md): $U$ preserves norms.
- [The spectrum of $x \mapsto f(x)\,y$ lies in $\{0, f(y)\}$](../../operator-theory/spectral-theory/spectrum-of-rank-one-operators/not-mem-spectrum-smul-right.md): the explicit bounded inverse of the mixing operator in the nonsingular case.
- [The singular rank-one perturbation $x\mapsto x+\alpha\langle w,x\rangle v$ of the identity with $1+\alpha\langle w,v\rangle=0$ has kernel $\mathbb Kv$ and range $w^\perp$](../../operator-theory/spectral-theory/spectrum-of-rank-one-operators/kernel-and-range-of-a-singular-rank-one-perturbation-of-the-identity.md): the kernel and range of the mixing operator in the exceptional case.
- [Orthogonal decomposition and best approximation along an orthonormal family](../separable-hilbert-spaces/orthogonal-decomposition-along-an-orthonormal-family.md): the coordinate projection formula for $P_E$.
- [Closed subspaces as ranges of orthogonal projections](../hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): $P_E$ is an orthogonal projection.
- [The Hilbert basis built from a dense orthonormal family retains its vectors](../orthogonal-systems-and-general-orthogonal-series/vectors-of-the-basis-from-a-dense-orthonormal-family.md): the orthonormal basis $(e_j)$ as a Hilbert basis.
- [Expansion in a Hilbert basis](../orthogonal-systems-and-general-orthogonal-series/hilbert-basis-expansion.md): norm convergence of $\sum_jc_je_j$.
- [Parseval’s identity for a Hilbert basis](../orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md): $\|\sum_jc_je_j\|=\|c\|_2$ and $\sum_j|\langle e_j,v\rangle|^2=1$.
- [Bessel's inequality](../separable-hilbert-spaces/bessel-inequality.md): for an orthonormal pair, in the upper and lower bounds.
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md): a bounded operator is determined by its values on the basis.
- [The subset sums of a summable nonnegative sequence form a closed set](../../sequences-and-series/convergence/real-sequences-and-subsequences/subset-sums-of-a-summable-nonnegative-sequence-form-a-closed-set.md): the infimum $d$ is attained.
- The inequality $2ab\le a^2+b^2$ (plain text).

## Expansion

- Check the orthonormal-basis setting against [Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*][teschl2014mathematical], 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §1.2, Theorem 1.3, (1.21)–(1.22), printed p. 47.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=59), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §1.2, Theorem 1.3, (1.21)–(1.22), printed p. 47, for the setting: orthonormal bases of a Hilbert space and the expansion of vectors in them.

The main result is derived here.

[teschl2014mathematical]: https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf
