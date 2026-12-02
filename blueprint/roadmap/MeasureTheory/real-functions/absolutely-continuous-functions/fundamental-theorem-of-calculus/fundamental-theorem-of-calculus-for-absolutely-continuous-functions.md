# Fundamental theorem of calculus for absolutely continuous functions

Let $f \colon \mathbb{R} \to \mathbb{R}$ and $a, b \in \mathbb{R}$, in either order, and suppose $f$ is absolutely continuous on the closed interval with endpoints $a$ and $b$. Let $f'(x)$ denote the derivative of $f$ at $x$ where $f$ is differentiable and $0$ where it is not. Then

$$\int_a^b f'(x)\,dx = f(b) - f(a),$$

where $\int_a^b = -\int_b^a$ when $b < a$. Moreover $f'$ is integrable on that interval, so the left side is an ordinary Lebesgue integral.

## Proof sketch

The derivative is interval integrable, and the indefinite integral $x \mapsto \int_a^x f'$ is absolutely continuous with derivative $f'$ almost everywhere. So $g = f - \int_a^{\cdot} f'$ is absolutely continuous with derivative $0$ almost everywhere on the interval, hence constant there, which gives $f(b) - f(a) = \int_a^b f'$.

## Sources

- Mathlib, `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` and `AbsolutelyContinuousOnInterval.intervalIntegrable_deriv`, modules `Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun` and `Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable`, at the pinned Mathlib commit.
