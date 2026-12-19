# A second solution from one nonvanishing solution

Let $p,q$ be continuous real functions on an open interval $I$. Suppose that $y_1\in C^2(I)$ is a known solution of $y''+p(x)y'+q(x)y=0$ and that $y_1$ is nowhere zero on $I$. Fix $a\in I$. A second solution, linearly independent of $y_1$, is

$$
y_2(x)=y_1(x)\int_a^x \frac{\exp\!\left(-\int_a^t p(s)\,ds\right)}{y_1(t)^2}\,dt.
$$

For instance, on an interval avoiding zero, $y_1(x)=x$ solves $y''+x^{-1}y'-x^{-2}y=0$. Reduction of order gives $1/x$ as a companion linearly independent of $x$.

## Depends on

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../continuous-differentiability-on-a-set.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): both integrations use a fixed base point in the same interval.

## Proof sketch

Write $y_2=y_1v$. The coefficient of $v$ vanishes because $y_1$ solves the homogeneous equation. Setting $w=v'$ leaves the first-order equation

$$
y_1w'+(2y_1'+p y_1)w=0.
$$

Thus $(y_1^2w)'=-p y_1^2w$. Multiplying by $\exp(\int_a^x p)$ makes the derivative of the product zero. Choose the product constant to be one and integrate $w$ to obtain the displayed formula. Since $w>0$, $v=y_2/y_1$ is not constant, so $y_2$ is not a scalar multiple of $y_1$. For the example the reduced equation is $xw'+3w=0$. Choosing the integration constants as in the example gives $w=-2/x^3$, $v=1/x^2$, and hence $y_2=1/x$.

## Proof depends on

- [Derivative of an interval integral at the upper endpoint](../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): the inner primitive differentiates to $p$, and the outer primitive differentiates to $w$.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): a zero derivative gives a constant integrating-factor product; the positive derivative of the ratio prevents proportionality.

## Sources

- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6, version 6.12 (December 11, 2026), [§2.1, Theorem 2.1.3 and the reduction-of-order construction, printed pp. 81–83](https://www.jirka.org/diffyqs/diffyqs.pdf#page=81), especially [the reduced equation, companion formula and worked example, p. 82](https://www.jirka.org/diffyqs/diffyqs.pdf#page=82). The nonvanishing hypothesis occurs in Exercise 2.1.8, p. 83; finding independent companions for the examples is posed as an exercise in Exercises 2.1.9(b) and 2.1.10(b), p. 83. Fixed lower limits choose constants in the two antiderivatives.
