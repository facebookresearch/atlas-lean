# Sturm–Liouville initial data at an interior point

Let $I=(a,b)$ and let $1/p,q,r$ be real and locally integrable on $I$, with $1/p,r>0$ almost everywhere. Write $\tau u=r^{-1}(-(pu')'+qu)$. Fix $c\in I$, $z,\alpha,\beta\in\mathbb C$ and a function $g:I\to\mathbb C$ with $rg$ locally integrable on $I$.

There is a unique solution $u:I\to\mathbb C$ with $u$ and its quasi-derivative $u^{[1]}=pu'$ locally absolutely continuous, satisfying

$$
(\tau-z)u=g\quad\text{almost everywhere on }I,\qquad
u(c)=\alpha,\quad u^{[1]}(c)=\beta.
$$

The initial data refer to the locally absolutely continuous representatives. No square integrability at either endpoint is required.

## Depends on

- [Sturm–Liouville expression with locally integrable coefficients](sturm-liouville-expression-with-locally-integrable-coefficients.md)
- [Integrability near every point of a subset](../../../../../MeasureTheory/integration/bochner-integration-and-integrability/local-integrability-along-a-set/integrability-near-every-point-of-a-subset.md): for $rg$ with respect to Lebesgue measure on $I$.
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): on every compact subinterval of $I$.

## Proof depends on

- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the integral equation based at $c$ in either direction.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): applied to real and imaginary components.
- [Completeness of bounded continuous maps into a closed Euclidean set](../../../../../Topology/function-spaces/completeness-of-bounded-continuous-maps.md): for paths on a compact interval with values in $\mathbb C^2$ viewed as $\mathbb R^4$.
- [Power series of the exponential function](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): the scalar majorant for the series of iterates.

## Expansion

Attach the factorial bound for iterates of the Volterra operator with an integrable matrix coefficient on a compact interval (Theorem 9.1, p. 219), and the absolute continuity and almost-everywhere derivative of the primitive of an integrable function (§2.7, p. 95).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=230), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §9.1, (9.1) and (i)–(iii), p. 217; existence and uniqueness in Theorem 9.1, (9.8)–(9.9), p. 218, and the Volterra argument on p. 219; §2.7, (2.117) and the following paragraph, p. 95.
