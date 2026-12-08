# Integral monotonicity characterizes optimality of truthful reports

Let $(\underline\theta, \bar\theta)$ be an open interval and $\Phi : (\underline\theta, \bar\theta)^2 \to \mathbb{R}$. Suppose that $\Phi(\cdot, \hat\theta)$ is Lipschitz on $(\underline\theta, \bar\theta)$ for every $\hat\theta$, and that $\bar\Phi(\theta) = \Phi(\theta, \theta)$ is Lipschitz on $(\underline\theta, \bar\theta)$; write $\bar\Phi'$ and $\partial\Phi(\cdot, \hat\theta)/\partial\theta$ for their derivatives, which exist almost everywhere. Then $\bar\Phi(\theta) \ge \Phi(\theta, \hat\theta)$ for all $\theta, \hat\theta \in (\underline\theta, \bar\theta)$ if and only if, for all $\theta, \hat\theta \in (\underline\theta, \bar\theta)$,

$$\int_{\hat\theta}^{\theta} \Big[\bar\Phi'(q) - \frac{\partial\Phi(q, \hat\theta)}{\partial\theta}\Big]\,dq \ge 0,$$

the integral oriented.

## Proof sketch

For fixed $\hat\theta$, $g(\theta) = \bar\Phi(\theta) - \Phi(\theta, \hat\theta)$ is Lipschitz, hence absolutely continuous on every compact subinterval (after scaling to a $1$-Lipschitz function), and $g(\hat\theta) = 0$; the fundamental theorem of calculus gives $g(\theta) = \int_{\hat\theta}^{\theta} g'$, which is the integral in the statement. So $g \ge 0$ for all $\theta$ exactly when the integral is nonnegative for all $\theta$.

## Depends on

- [Lipschitz functions are differentiable almost everywhere](../../../../Analysis/real-functions/differential-calculus/lipschitz-functions-are-differentiable-almost-everywhere.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)

## Proof depends on

- [A $1$-Lipschitz function on $[a,b]$ is absolutely continuous with essentially bounded derivative](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/lipschitz-functions/absolutely-continuous-on-interval-and-e.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Sources

- Alessandro Pavan, Ilya Segal and Juuso Toikka, "Dynamic Mechanism Design: A Myersonian Approach", Econometrica 82(2) (2014), 601–653, doi:10.3982/ECTA10269, Section 3.3, Lemma 1 with its proof (pp. 621–622).
