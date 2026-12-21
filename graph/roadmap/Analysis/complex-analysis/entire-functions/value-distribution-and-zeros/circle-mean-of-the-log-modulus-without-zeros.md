# Circle mean of the log modulus of a zero-free analytic function

Let $c\in\mathbb C$, $R\in\mathbb R$ and $g:\mathbb C\to\mathbb C$. Suppose $g$ is complex analytic at every point of the closed disc

$$
D=\{z\in\mathbb C:|z-c|\le |R|\}
$$

and $g(z)\ne 0$ for every $z\in D$. Then the mean of the natural logarithm of the modulus on the circle is its value at the centre:

$$
\frac{1}{2\pi}\int_0^{2\pi}\log\bigl|g(c+R e^{it})\bigr|\,dt=\log|g(c)|.
$$

The parametrization uses the signed $R$, including $R=0$. The average is with respect to the angle $t$.

## Sources

- The mathlib Community, *Mathlib* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`AnalyticOnNhd.circleAverage_log_norm_of_ne_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/JensenFormula.lean#L251-L260), for the identity, and [`Real.circleAverage`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CircleAverage.lean#L49-L60) and [`circleMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/CircleMap.lean#L31), for the angular normalization and parametrization.
