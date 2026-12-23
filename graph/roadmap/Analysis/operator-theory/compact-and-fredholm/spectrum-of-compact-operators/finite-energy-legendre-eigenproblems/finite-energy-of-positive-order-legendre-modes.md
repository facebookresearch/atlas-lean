# Finite energy of the positive-order Legendre modes

For integers $1\le m\le n$, let $v=P_n^m$ be the real associated Legendre function on $J=(-1,1)$ and put $p(x)=1-x^2$. Then $v$ is not identically zero on $J$ and has finite energy:

$$
\int_J\left(p(x)|v'(x)|^2+\frac{|v(x)|^2}{p(x)}\right)\,dx<\infty.
$$

## Depends on

- [Associated Legendre functions on the interval](associated-legendre-functions-on-the-interval.md)
- [A derivative vector at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Lower Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [Evaluating the formal derivative](../../../../calculus-in-normed-spaces/frechet-derivatives/differentiation-of-polynomial-functions/evaluating-the-formal-derivative.md)
- [Derivative of a product of functions with values in a normed algebra](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Fréchet derivative of a composition](../../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)
- [Continuous maps on a compact space are bounded](../../../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md): for the polynomial factors on $[-1,1]$.
- [Monotonicity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md)

## Sources

- Víctor Domínguez, Norbert Heuer and Francisco-Javier Sayas, [*Hilbert scales and Sobolev spaces defined by associated Legendre functions*](https://arxiv.org/pdf/0909.4266v1), *Journal of Computational and Applied Mathematics* 235 (2011), 3481–3501. In arXiv:0909.4266v1 see §2, (1)–(2), pp. 5–6, and §3, the space $Y$ on p. 7 and its orthogonal family on pp. 9–10. The paper omits the factor $(-1)^m$ in $P_n^m$. For the weighted polynomial estimate see §7, $Z_1=Y$ on p. 20 and Lemma 7.4 with $k=1$, pp. 21–22.
- NIST, *Digital Library of Mathematical Functions*, release 1.2.9 (15 December 2026), [§14.7(ii), (14.7.10)](https://dlmf.nist.gov/14.7.E10) for the sign convention and [§14.17(iii), (14.17.8)](https://dlmf.nist.gov/14.17.E8) with $l=m$ for the strictly positive integral of $|v|^2/p$.
