# Weak product rule for a smooth Sobolev cutoff

**Lemma (Kinnunen, §1.3, Lemma 1.14(5), first-order case).** Let $\Omega\subseteq\mathbb R^n$ be open and $1\le p\le\infty$. Suppose $u\in W^{1,p}(\Omega)$, so that $u$ and its first weak partial derivatives belong to $L^p(\Omega)$. If $\eta\in C_c^\infty(\Omega)$ is smooth with compact support in $\Omega$, then $\eta u\in W^{1,p}(\Omega)$. For each coordinate $j=1,\ldots,n$, the weak partial derivative is

$$
D_j(\eta u)=\eta D_j u+uD_j\eta.
$$

**Proof.** For any test function $\varphi\in C_c^\infty(\Omega)$, the product $\eta\varphi$ is also a test function. Apply the classical product rule to $\eta\varphi$ and then use the defining identity for $D_j u$ with this test function:

$$
\begin{aligned}
\int_\Omega \eta u\,D_j\varphi\,dx
&=\int_\Omega u\,D_j(\eta\varphi)\,dx-\int_\Omega u\varphi\,D_j\eta\,dx\\
&=-\int_\Omega (\eta D_j u+uD_j\eta)\,\varphi\,dx.
\end{aligned}
$$

The cutoff and its first derivatives are bounded because they are smooth and compactly supported. Thus $\eta u$ and the displayed weak derivatives all belong to $L^p(\Omega)$.

## Depends on

- [Weak partial derivative on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Hölder's inequality with an essentially bounded factor](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/e-lp-norm-le-e-lp-norm-mul-e-lp-norm-top.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§1.3, Lemma 1.14(5), p. 9](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=12) and [the first-order case of its proof, p. 10](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=13).
