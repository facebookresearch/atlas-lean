# A bounded function whose Laplace transform vanishes at every binomial coefficient

There is a measurable function $g$ on $[0, \infty)$ with $\lvert g \rvert \le 1$, nonzero on a set of positive Lebesgue measure, such that

$$\int_0^\infty e^{-\binom{m}{2} s}\, g(s)\, ds = 0 \qquad \text{for every } m \ge 2.$$

Construction: since $\sum_{m \ge 2} 1/\binom{m}{2} = 2 < \infty$, the Müntz–Szász theorem in $L^1[0, 1]$ shows that the span of the monomials $x^{\binom{m}{2}}$, $m \ge 2$, is not dense, so there is a nonzero $h \in L^\infty[0, 1]$ with $\int_0^1 x^{\binom{m}{2}} h(x)\, dx = 0$ for all $m \ge 2$. Then $g(s) = h(e^{-s})\, e^{-s} / \lVert h \rVert_\infty$ works, by the substitution $x = e^{-s}$.

## Depends on

- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Partial sums of the reciprocals of $\binom{m}{2}$](../../kingman-s-coalescent-and-watterson-s-estimator/sum-inv-choose-two.md)
- [Change of variables in the Lebesgue integral on the line](../../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md)
- [Non-density of positive powers in $L^1[0,1]$](../../../../Analysis/approximation-theory/polynomial-approximation-and-interpolation/non-density-of-positive-powers-in-l1.md)
- [Bounded annihilators of powers in $L^1[0,1]$](../../../../Analysis/approximation-theory/polynomial-approximation-and-interpolation/bounded-annihilators-of-powers-in-l1.md)
- [Hahn–Banach characterisation of density by the vanishing of the continuous annihilator](../../../../Analysis/banach-spaces/duality-and-weak-topologies/annihilators-and-the-bipolar-theorem/topological-annihilator-eq-bot-iff-dense.md)
- [Representation of the dual of $L^1$ by $L^\infty$ on a σ-finite measure space](../../../../MeasureTheory/lp-spaces/duality-of-lp-spaces/dual-of-l1/l1-dual-sigma-finite.md)
- [Change of variables for the Bochner integral under an injective differentiable map](../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)
- [Almost-everywhere vanishing of a nonnegative function with zero integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)

## Expansion

1. A measurable representative of the annihilator $h$ with $\lvert h(x)\rvert \le \lVert h\rVert_\infty$ at every $x \in [0,1]$.
2. Absolute convergence of the Laplace integral of $g$ at each $\binom{m}{2}$, $m \ge 2$, and its equality to the corresponding moment of $h$ divided by $\lVert h\rVert_\infty$.
3. Positive Lebesgue measure of $\{s \ge 0 : h(e^{-s}) \ne 0\}$ for nonzero $h \in L^\infty[0,1]$. The requirement that $g$ be nonzero on a set of positive measure excludes a function nonzero only on a null set, such as the indicator of $\{0\}$.

## Sources

- S. Myers, C. Fefferman and N. Patterson, Can one learn history from the allelic spectrum?, *Theor. Popul. Biol.* 73 (2008), 342–348 (construction).
