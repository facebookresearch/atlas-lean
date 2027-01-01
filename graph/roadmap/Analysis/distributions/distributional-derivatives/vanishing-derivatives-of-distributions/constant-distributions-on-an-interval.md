# Constant distributions on an interval

Let $I=(a,b)$ with $a,b\in\mathbb R$ and $a<b$. Let $T$ be a distribution on $I$, that is, a continuous complex-linear functional on $C_c^\infty(I;\mathbb C)$, the space of smooth compactly supported complex test functions on $I$.

The distributional derivative $T'$ vanishes if and only if $T$ is represented by a constant. Explicitly, $T(\varphi')=0$ for every test $\varphi$ if and only if there exists $c\in\mathbb C$ such that for every test $\varphi$,

$$
T(\varphi)=c\int_I\varphi(x)\,dx.
$$

## Depends on

- [Distribution Derivative](../../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/subanalytic-sheaves-and-tempered-distributions/tempered-distribution-section-models/distribution-derivative.md)
- [Complex Distribution](../../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/subanalytic-sheaves-and-tempered-distributions/tempered-distribution-section-models/complex-distribution.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Standard Friedrichs mollifier on Euclidean space](../../../function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md): center a test of integral one at the midpoint of $I$ with support radius less than $(b-a)/2$.
- [Compactly supported primitive after subtracting the coordinate integral](compactly-supported-primitive-of-a-corrected-test-function.md): use one dimension and extend the tests by zero. The primitive vanishes on both sides of a closed subinterval of $I$ containing both supports.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): a test vanishes near both endpoints.

## Sources

- Michael Kunzinger, [*Theory of Distributions*](https://www.mat.univie.ac.at/~mike/teaching/ss19/distributions.pdf#page=48), University of Vienna, summer term 2019, §3.4, Theorem 3.4.4(i), pp. 42–43; §3.1, Definition 3.1.1 and the iterated derivative formula, p. 27; §1.2, Theorem 1.2.3(i), p. 5 (distribution represented by a function) (not read; unverified).
