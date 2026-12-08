# Critical scaling m*(beta) ~ sqrt(3(beta - 1)) and second-order transition

As $\beta \downarrow 1$, the Curie–Weiss spontaneous magnetization vanishes with mean-field critical exponent $1/2$ as $m^*(\beta) / \sqrt{3(\beta - 1)} \to 1$, and the infinite-volume pressure $p(\beta)$ suffers a jump discontinuity in $p''(\beta)$ at $\beta = 1$.

Let $p(\beta) = \sup_{m \in [-1, 1]} (\frac{\beta m^2}{2} - I(m))$ be the infinite-volume Curie–Weiss pressure for $\beta > 0$, and let $m^*(\beta) \in [0, 1)$ be its nonnegative maximizer ($m^*(\beta) = 0$ for $0 < \beta \le 1$, and the unique positive solution of $m = \tanh(\beta m)$ for $\beta > 1$).

**Theorem.**

1. (Critical magnetization scaling with mean-field exponent $1/2$.) The function $\beta \mapsto m^*(\beta)$ is continuous on $(0, \infty)$, strictly increasing and real-analytic on $(1, \infty)$, and satisfies

$$
\lim_{\beta \downarrow 1} \frac{m^*(\beta)}{\sqrt{3(\beta - 1)}} = 1.
$$

(Proof: as $\beta \downarrow 1$, $m^*(\beta) \downarrow 0$, and the Taylor expansion $\tanh x = x - \frac{x^3}{3} + O(x^5)$ applied to $m^* = \tanh(\beta m^*)$ gives $0 = (\beta - 1) m^* - \frac{\beta^3}{3} (m^*)^3 + O((m^*)^5)$; dividing by $m^* > 0$ yields $(m^*(\beta))^2 = 3(\beta - 1) \beta^{-3} (1 + O(\beta - 1))$, hence $m^*(\beta) / \sqrt{3(\beta - 1)} \to 1$.)

2. (Non-analyticity and second-order phase transition at $\beta_c = 1$.) The pressure $p(\beta)$ is continuously differentiable on all of $(0, \infty)$ with first derivative

$$
p'(\beta) = \frac{1}{2}\, m^*(\beta)^2 = \begin{cases} 0 & \text{for } 0 < \beta \le 1, \\ \frac{1}{2}\, m^*(\beta)^2 > 0 & \text{for } \beta > 1. \end{cases}
$$

On $(1, \infty)$, implicit differentiation of $m^* = \tanh(\beta m^*)$ gives $(m^*)'(\beta) = m^*(1 - (m^*)^2) / (1 - \beta(1 - (m^*)^2))$, so $p''(\beta) = m^*(\beta)\,(m^*)'(\beta)$ exists and converges as $\beta \downarrow 1$:

$$
\lim_{\beta \uparrow 1} p''(\beta) = 0,
\qquad
\lim_{\beta \downarrow 1} p''(\beta) = \lim_{\beta \downarrow 1} \frac{(m^*)^2(1 - (m^*)^2)}{1 - \beta(1 - (m^*)^2)} = \frac{3}{2}.
$$

Thus $p(\beta)$ fails to be twice differentiable (hence fails to be real-analytic) at $\beta = 1$, in sharp contrast to every finite-$N$ pressure $p_N(\beta)$.

## Depends on

- [Binary Cramér rate function and magnetization-shell bounds](binary-cramer-rate-function-and-shell-bounds.md): binary Cramér rate function $I(m)$
- [Exact infinite-volume pressure of the Curie–Weiss model](curie-weiss-infinite-volume-pressure.md): exact infinite-volume pressure $p(\beta)$
- [Curie–Weiss mean-field equation m = tanh(beta m) and pitchfork bifurcation](curie-weiss-self-consistency-and-bifurcation.md): uniqueness and equation $m^*(\beta) = \tanh(\beta m^*(\beta))$ for $\beta > 1$
- [Finite-volume spin-flip symmetry and analyticity of the Curie–Weiss model](curie-weiss-finite-volume-symmetry-and-analyticity.md): contrast with real-analyticity of finite-$N$ pressures $p_N(\beta)$
- [Curie–Weiss mean-field magnet](../../spin-models/curie-weiss-mean-field-magnet.md): spontaneous magnetization critical scaling at $J = 1, h = 0$

## Proof depends on

- [Curie–Weiss mean-field equation m = tanh(beta m) and pitchfork bifurcation](curie-weiss-self-consistency-and-bifurcation.md): implicit-function regularity and Taylor expansion of $\tanh(\beta m^*)$
- [Curie–Weiss mean-field magnet](../../spin-models/curie-weiss-mean-field-magnet.md): asymptotic $m^*(\beta)^2 / (3(\beta - 1)) \to 1$

## Sources

- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 2, Theorem 2.9, [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
- R. S. Ellis, *Entropy, Large Deviations, and Statistical Mechanics*, Springer, 1985, Chapter IV, §IV.4, [doi:10.1007/978-1-4613-8533-2](https://doi.org/10.1007/978-1-4613-8533-2).
