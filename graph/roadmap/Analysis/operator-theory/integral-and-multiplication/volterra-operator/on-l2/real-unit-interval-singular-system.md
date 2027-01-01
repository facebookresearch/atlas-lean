# Singular system of integration on real $L^2([0,1])$

On the real Hilbert space $H=L^2([0,1],dx;\mathbb R)$ let $J:H\to H$ send $f\in H$ to the class of $x\mapsto\int_0^x f(t)\,dt$. For $i=1,2,\ldots$ and $0\le t\le1$ put

$$
\sigma_i=\frac{2}{(2i-1)\pi},\qquad
u_i(t)=\sqrt{2}\cos\big((i-\tfrac12)\pi t\big),\qquad
v_i(t)=\sqrt{2}\sin\big((i-\tfrac12)\pi t\big).
$$

The $\sigma_i$ are the singular values of $J$ in decreasing order. Both $(u_i)_{i\ge1}$ and $(v_i)_{i\ge1}$ are orthonormal bases of $H$, with

$$
Ju_i=\sigma_i v_i,\qquad J^*v_i=\sigma_i u_i \qquad (i\ge 1).
$$

## Depends on

- [The real Hilbert space $L^2([0,1])$](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/l2-unit-interval.md)
- [Bounded linear operators](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Lebesgue measure restricted to the unit interval](../../../../../MeasureTheory/lp-spaces/reverse-h-lder-inequality/icc01.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Interval integration](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Hilbert-space adjoint](../../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Singular systems of compact operators on real Hilbert spaces](../../../compact-and-fredholm/ill-posed-problems-and-regularization/regularization-of-ill-posed-linear-equations/singular-value-expansion-of-a-compact-operator.md)
- [Cosine on the real axis](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-cosine-on-the-real-axis.md) and [sine on the real axis](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-sine-on-the-real-axis.md)

## Proof depends on

- [The real integral operator with an $L^2$ kernel](../../integrable-kernel-mul-and-exists-clm-int.md)
- [Fubini's theorem on a triangle](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/integral-mul-integral-swap.md)
- [Differentiation at the variable endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Zeros of cosine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/zeros-of-the-complex-cosine.md)
- [Spectral theorem for compact self-adjoint operators](../../../spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md)

## Expansion

Supply the real-operator prerequisites from Fact 1 for $J$ and $J^*$, including compactness and injectivity. Separate the real mixed boundary problem of §4 from the normalisation of its solutions and the construction of the output basis in §3.

## Sources

- Ronny Ramlau, Christoph Koutschan and Bernd Hofmann, [*On the singular value decomposition of n-fold integration operators*](https://www.tu-chemnitz.de/mathematik/inverse_probleme/fulltext/RKH.pdf#page=8), chapter 11 in *Inverse Problems and Related Topics*, Springer, 2020, pp. 237–256. Locators refer to the linked author version: §1, (2), Facts 1–2 and (4)–(5), pp. 2–3, for real scalars, completeness and the two identities; §3, (7) and the paragraph following it, p. 4; §4, Proposition 5, p. 8, for the explicit singular system.
