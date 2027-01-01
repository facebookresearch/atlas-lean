# Sine expansion for a layer with one drained face

Measure depth $x$ from the drained face in units of the layer thickness. In the real space
$L^2(0,1)$ with Lebesgue measure, the functions

$$
s_n(x)=\sqrt{2}\sin\big((n-\tfrac12)\pi x\big),\qquad n=1,2,\ldots,
$$

form an orthonormal basis. For every $g\in L^2(0,1)$, with $b_n=\int_0^1 g(x)s_n(x)\,dx$,

$$
\lim_{N\to\infty}\left\|g-\sum_{n=1}^N b_ns_n\right\|_2=0,
\qquad \sum_{n=1}^\infty |b_n|^2=\|g\|_2^2.
$$

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Real or complex inner product](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the real coefficient integrals.

## Proof depends on

- [The sine Hilbert basis of $L^2([0,1])$](../../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): completeness on the doubled interval.
- [Change of variables on the line](../../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md): reflection and scaling of the interval.
- [Squared $\ell^2$ norm](../../../../Analysis/function-spaces/rellich-kondrachov-theorem/norm-sq-eq-tsum.md): the coefficient norm identity.

## Sources

- Ronny Ramlau, Christoph Koutschan and Bernd Hofmann, [*On the singular value decomposition of n-fold integration operators*](https://www.tu-chemnitz.de/mathematik/inverse_probleme/fulltext/RKH.pdf), in *Inverse Problems and Related Topics*, Springer, 2020, Chapter 11, pp. 237–256. Author version: §1, p. 2 after (2), and Fact 2, p. 3, for the real space and completeness; §4, Proposition 5, p. 8, for the functions $v_i$.
- Mathlib, [Hilbert basis expansion and inner product formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L445-L473), for the norm convergence and Parseval identity of an orthonormal basis.

## Related topics

- [Singular system of Volterra integration on an interval](../../../../Analysis/operator-theory/integral-and-multiplication/volterra-operator/on-l2/singular-system-on-an-interval.md): the output basis in complex $L^2$.
