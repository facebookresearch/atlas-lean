# Prescribing maximal-domain data at a regular endpoint

Let $\tau$ be a Sturm–Liouville expression on $I=(a,b)$ with coefficients $p,q,r$, and let $e$ be a regular endpoint of $I$. For every $\alpha,\beta\in\mathbb C$ there exists $g$ in the maximal domain $D(\tau)$ with

$$
g(e)=\alpha,\qquad g^{[1]}(e)=\beta.
$$

These are the one-sided limits from inside $I$ of the locally absolutely continuous representatives of $g$ and $g^{[1]}=pg'$. No regularity assumption is made at the opposite endpoint.

## Depends on

- [Sturm–Liouville expression with locally integrable coefficients](sturm-liouville-expression-with-locally-integrable-coefficients.md)
- [Regularity of a Sturm–Liouville endpoint](regularity-at-one-endpoint.md)
- [Maximal domain of the Sturm–Liouville expression](maximal-domain-in-the-weighted-square-integrable-space.md)
- [Continuous traces at a regular Sturm–Liouville endpoint](continuous-traces-at-a-regular-endpoint.md)

## Proof depends on

- [Sturm–Liouville initial data at an interior point](initial-data-at-an-interior-point.md): the homogeneous equation near $e$, with $e$ interior to an extended interval.
- [Continuous maps on a compact space are bounded](../../../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md): for weighted square integrability on a closed interval ending at $e$.
- [Variation of parameters in quasiderivative coordinates](../../../linear-systems-and-fundamental-matrices/duhamel-s-formula/variation-of-parameters-in-quasiderivative-coordinates.md): the interpolation step on an interior subinterval.

## Expansion

Attach the two-point interpolation in Problem 9.1 (§9.1, p. 222): on $[c,d]\subset I$ with $c<d$, prescribe both the value and quasi-derivative at each end with square-integrable forcing for $r\,dx$. This is the step for joining the local solution to zero away from $e$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=233), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §9.1, (9.1)–(9.3), pp. 217–218, and the example after Lemma 9.4, p. 221, which invokes arbitrary data in the left-end notation. See also the one-end localization in the proof of Lemma 9.4, p. 221, and Problem 9.1, p. 222, which poses the interior interpolation as an exercise and points to Lemma 9.2, (9.10), p. 219.
