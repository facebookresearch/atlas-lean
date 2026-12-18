# Supremum and endpoint traces from the two interval Sobolev norms

Let $I=(a,b)$ be a nonempty real interval, possibly unbounded, and let $f\in H^1(I;\mathbb C)$. Use its locally absolutely continuous representative and Lebesgue $L^2(I)$ norms. Write $L=b-a$ for the interval length, with $1/L=0$ if the length is infinite. Then

$$\|f\|_\infty^2\le \frac{\|f\|_2^2}{L}+2\|f\|_2\|f'\|_2.$$

If $f$ has zero endpoint traces, the estimate is $\|f\|_\infty^2\le 2\|f\|_2\|f'\|_2$, with no length term even on a bounded interval. The one-sided endpoint values define a continuous linear map $H^1(I;\mathbb C)\to\mathbb C^2$, $f\mapsto(f(a),f(b))$, where an infinite endpoint has trace zero. Its kernel, the zero-trace space $H^1_0(I)$, is closed.

## Depends on

- [Completeness of Sobolev spaces on open domains](../sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): here $H^1$ uses the norm $(\|f\|_2^2+\|f^\prime\|_2^2)^{1/2}$ and the derivative is weak. In one dimension its locally absolutely continuous representative has this derivative almost everywhere.
- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): absolute continuity on every compact subinterval makes interior point evaluation of the chosen representative unambiguous; the values at the possibly missing endpoints are one-sided limits.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): on a compact subinterval apply the fundamental theorem to the real function $|f|^2$. Its derivative is $2\operatorname{Re}(\overline f f^\prime)$ almost everywhere. Hence $|f(x)|^2\le |f(y)|^2+2\int_I |f f^\prime|$ for any interior $x,y$. If $L$ is finite, averaging in $y$ gives the term $\|f\|_2^2/L$. If $L$ is infinite, take $y$ tending to an infinite end with $f(y)\to0$; such a sequence exists by square integrability.
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): Cauchy–Schwarz bounds the integral of $|f f^\prime|$ by $\|f\|_2\|f^\prime\|_2$. In particular the derivative of $|f|^2$ is integrable, so $|f|^2$ has a limit at each infinite endpoint; the sequence just used shows it is zero there. At a finite endpoint, $f^\prime$ is integrable in a one-sided neighborhood, so $f$ itself has a limit. For a zero-trace function take $y$ to an endpoint instead of averaging. Finally $2\|f\|_2\|f^\prime\|_2\le\|f\|_2^2+\|f^\prime\|_2^2$ bounds both endpoint values by a constant times the $H^1$ norm. The kernel of the resulting continuous trace map is closed.

## Related topics

- [Sup-norm bound by the $H^1$ energy for functions vanishing at both ends](s-sup-norm-sq-le-half-integral-sq-add-de.md): an additive half-energy bound on a finite interval, under zero values at both endpoints.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=108), AMS Graduate Studies in Mathematics 157 (2014), §2.7, Problem 2.33, (2.124)–(2.126), printed p. 96. The two supremum estimates, boundedness of the endpoint map and closedness of its kernel are posed as an exercise in Problem 2.33. See (2.120)–(2.121) and Lemma 2.31, p. 95, for the interval representatives and limits; the zero-trace convention is (2.122), p. 96.
