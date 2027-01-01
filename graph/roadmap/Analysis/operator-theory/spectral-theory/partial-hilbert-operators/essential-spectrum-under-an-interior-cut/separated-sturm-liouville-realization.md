# Self-adjoint separated Sturm–Liouville realization

Let $I=(a,b)$ be a nonempty open interval in $\mathbb R$, possibly unbounded. Take real measurable $p,q,r$ with $p,r>0$ almost everywhere and $p^{-1},q,r$ Lebesgue integrable on every compact subinterval of $I$. In the complex Hilbert space $H=L^2(I,r\,dx)$ with inner product $\langle f,g\rangle=\int_I\overline f g\,r\,dx$, let $D_{\max}$ consist of the vectors for which $f$ and $pf'$ have locally absolutely continuous representatives and $\tau f=r^{-1}(-(pf')'+qf)$ belongs to $H$, with derivatives taken almost everywhere. For $f,g\in D_{\max}$ put $W_x(f,g)=f(x)(pg')(x)-(pf')(x)g(x)$ using those representatives, and write $W_e(f,g)$ for its limit from inside $I$ at $e\in\{a,b\}$. At each endpoint $e$ where $W_e$ is not identically zero on $D_{\max}\times D_{\max}$, choose $v_e\in D_{\max}$ such that $W_e(\overline{v_e},v_e)=0$ and $W_e(v_e,g)\ne 0$ for some $g\in D_{\max}$. The operator $Af=\tau f$ on the domain of all $f\in D_{\max}$ satisfying $W_e(v_e,f)=0$ at each endpoint with a chosen $v_e$ is self-adjoint. No condition is imposed at an endpoint where $W_e$ vanishes identically.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [The adjoint of a partial linear map](../adjoint-of-a-partial-linear-map.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Maximal adjoint of the compactly supported realization](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/minimal-and-maximal-sturm-liouville-domains/maximal-adjoint-of-the-compactly-supported-realization.md)
- [Initial data determine a Sturm–Liouville solution](sturm-liouville-initial-value-problem.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf, §9.1, (9.3), (9.5) and (9.7), p. 218; §9.2, Theorem 9.6, self-adjointness assertion, p. 223.
