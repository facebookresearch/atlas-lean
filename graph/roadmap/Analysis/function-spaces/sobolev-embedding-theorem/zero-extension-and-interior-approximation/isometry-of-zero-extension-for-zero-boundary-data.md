# Zero extension preserves the Sobolev norm and extends each weak derivative

Let $\Omega\subseteq\mathbb R^n$ be open, $1\le p<\infty$, and $u\in W^{1,p}_0(\Omega)$. For a function $v$ on $\Omega$, write $Ev$ for the function equal to $v$ on $\Omega$ and to zero on all of $\mathbb R^n\setminus\Omega$.

Then $Eu\in W^{1,p}(\mathbb R^n)$. For every $j=1,\ldots,n$ its $j$th weak partial derivative satisfies

$$
 D_j(Eu)=E(D_j u)\qquad\text{Lebesgue-almost everywhere on }\mathbb R^n.
$$

The extension preserves the full first-order Sobolev norm:

$$
\|Eu\|_{W^{1,p}(\mathbb R^n)}=\|u\|_{W^{1,p}(\Omega)}.
$$

Here the $p$th power of the norm is the sum of the $p$th powers of the $L^p$ norms of the function and of its $n$ weak partial derivatives.

The identity for the weak partial derivatives also gives $\nabla(Eu)=E(\nabla u)$ almost everywhere, so the version of the norm built from the Euclidean length of the weak gradient is preserved too:

$$
\int_{\mathbb R^n} (|Eu|^p+|\nabla(Eu)|^p)\,dx
=\int_{\Omega} (|u|^p+|\nabla u|^p)\,dx.
$$

**Proof.** Take smooth functions $u_k$ compactly supported in $\Omega$ that converge to $u$ in $W^{1,p}(\Omega)$. For any smooth, compactly supported test function $\varphi$ on $\mathbb R^n$ and coordinate $j$, integration by parts gives $\int_\Omega u_k\,\partial_j\varphi\,dx=-\int_\Omega (\partial_j u_k)\varphi\,dx$. Hölder's inequality passes both integrals to the limit, also for $p=1$, where $\varphi$ and its derivatives are bounded. Since $Eu=0$ off $\Omega$, the resulting identity on $\mathbb R^n$ identifies the weak derivative $D_j(Eu)$ with $E(D_j u)$. The zero extensions of $u$ and its weak derivatives belong to $L^p$, and integrating gives both norm equalities.

## Depends on

- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../mem-sobolev-wk.md)
- [Weak partial derivative on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Hölder's inequality with an essentially bounded factor](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/e-lp-norm-le-e-lp-norm-mul-e-lp-norm-top.md)
- [Weak gradients are unique almost everywhere](../../../../Biology/cancer-genomics/spatial-and-pde-tumour-growth/nonlocal-transport-model-of-tumour-growth/ae-eq.md)
- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [Integration by parts for interior smooth functions against whole-space tests](interior-integration-by-parts-against-whole-space-tests.md)
- [Sobolev approximation preserves pairings with whole-space tests](sobolev-approximation-pairings-with-whole-space-tests.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§1.9, Theorem 1.25 and proof, pp. 22–23](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=25) (componentwise weak-gradient extension and exact norm equality); [§1.2, Definition 1.8 and the norm following it, pp. 4–5](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=7).
- Kinnunen, [§1.9, Definition 1.23, p. 21](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=24) (the zero-boundary space and its norm).
