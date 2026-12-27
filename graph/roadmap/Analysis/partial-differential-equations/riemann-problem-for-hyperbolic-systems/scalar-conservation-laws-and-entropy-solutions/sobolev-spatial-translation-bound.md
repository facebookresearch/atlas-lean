# Spatial translation bound for Sobolev functions on $\mathbb R^n$

Let $n\ge 2$ be an integer and $1\le p<n$. Write $p'=p/(p-1)$ for $p>1$ and $p'=\infty$ for $p=1$. For a vector $v\in\mathbb R^n$ use $|v|_r=(\sum_{i=1}^n|v_i|^r)^{1/r}$ for $1\le r<\infty$ and $|v|_\infty=\max_i |v_i|$.

For every real $f\in W^{1,p}(\mathbb R^n)$ and every $h\in\mathbb R^n$,

$$
\int_{\mathbb R^n}|f(x+h)-f(x)|^p\,dx
\le |h|_{p'}^p\int_{\mathbb R^n}|\nabla f(x)|_p^p\,dx.
$$

Here $f$ and its weak first partial derivatives belong to $L^p$ for Lebesgue measure, and $\nabla f$ is the vector of those derivatives.

## Depends on

- [Sobolev class on an open set](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Weak derivative on a set](../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Hadamard's lemma](../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-s-theorem-in-several-variables/eq-add-segment-average-fderiv-apply-sub.md): the segment integral for smooth functions.
- [Jensen's inequality](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)
- [Hölder's inequality](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): counting measure on the coordinates for $p>1$.
- [Hölder's inequality with an essentially bounded factor](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/e-lp-norm-le-e-lp-norm-mul-e-lp-norm-top.md): the endpoint $p=1$.
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md): translation invariance of Lebesgue measure.
- [Meyers–Serrin theorem](../../../function-spaces/sobolev-spaces-and-variational-foundations/meyers-serrin-density-theorem.md)
- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md)

## Sources

- H. Hanche-Olsen and H. Holden, [*The Kolmogorov–Riesz compactness theorem*](https://arxiv.org/pdf/0906.4883v2#page=8), *Expositiones Mathematicae* 28 (2010), 385–394. Version read: arXiv:0906.4883v2, §5, vector norm and range of Theorem 10, p. 7; translation estimate in its proof between (2) and (3), p. 8.
