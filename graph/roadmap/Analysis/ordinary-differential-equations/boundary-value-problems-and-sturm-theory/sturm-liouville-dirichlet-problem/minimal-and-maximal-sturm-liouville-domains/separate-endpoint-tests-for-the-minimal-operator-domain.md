# Separate endpoint tests for the minimal operator domain

On an open interval $I=(a,b)$ let $p,r>0$ almost everywhere and let $1/p,q,r$ be real and locally integrable. Work in $H=L^2(I,r\,dx;\mathbb C)$. Write $f^{[1]}=pf'$ and $\tau f=r^{-1}(-(f^{[1]})'+qf)$. Let $D_{\max}$ consist of the $f\in H$ having representatives for which $f,f^{[1]}$ are locally absolutely continuous and $\tau f\in H$. Define $T_c f=\tau f$ on the members of $D_{\max}$ supported in compact subsets of $I$. For $f,g\in D_{\max}$ set $W_x(f,g)=f(x)g^{[1]}(x)-f^{[1]}(x)g(x)$, with $W_a,W_b$ the respective one-sided endpoint limits. The graph closure $T_{\min}=\overline{T_c}$ acts by $\tau$ on exactly the domain

$$D(T_{\min})=\{f\in D_{\max}:W_a(f,g)=W_b(f,g)=0\text{ for every }g\in D_{\max}\}.$$

At a regular left endpoint, meaning $a$ is finite and $1/p,q,r$ are integrable up to $a$, the left test is equivalent to $f(a)=f^{[1]}(a)=0$. Both values are one-sided limits at $a$, as are the corresponding boundary values of the tests $g$. This condition does not replace the test at the right endpoint. Here the brackets are bilinear; replacing every test $g$ by its conjugate gives an equivalent universal condition because the coefficients are real.

## Depends on

- [Closable operator and its closure](../../../../operator-theory/symmetric-and-closed-unbounded-operators/closable-operator-and-closure.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Closedness of a partial linear map](../../../../operator-theory/spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on

- [Closedness of the adjoint, and the closure as the double adjoint](../../../../operator-theory/symmetric-and-closed-unbounded-operators/adjoint-is-closed-and-closure-is-double-adjoint.md)
- [Maximal adjoint of the compactly supported realization](maximal-adjoint-of-the-compactly-supported-realization.md): the double adjoint tests against the whole maximal domain. The integrated identity first gives equality of the endpoint pairings. To isolate the left one, replace a maximal-domain test by one agreeing with it near $a$ and vanishing near $b$; then isolate the right one. At a regular left end the two traces of the test can be prescribed independently, so both coefficients in the determinant must vanish.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): the weighted products in the Lagrange identity are integrable since $f,g,\tau f,\tau g$ belong to $H$. Starting at a fixed interior point lets the bracket have a finite one-sided limit at each end, including an infinite end.
- [Endpoint Lagrange identity on the maximal Sturm–Liouville domain](endpoint-lagrange-identity.md)

## Expansion

Attach the one-end localization used in the proof of Lemma 9.4, p. 221: for each maximal-domain test and either choice of endpoint, construct a maximal-domain test that agrees with it near the chosen endpoint and vanishes near the opposite endpoint. This is needed for finite and infinite endpoints alike. The proof points to the interior trace-interpolation exercise in Problem 9.1, p. 222.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=232), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.1, (9.5), (9.7), p. 218, Lemma 9.4, (9.12), pp. 220–221, and the regular-left-endpoint example on p. 221. The one-end localization used in the endpoint-separation step is posed as an exercise in Problem 9.1, p. 222.
