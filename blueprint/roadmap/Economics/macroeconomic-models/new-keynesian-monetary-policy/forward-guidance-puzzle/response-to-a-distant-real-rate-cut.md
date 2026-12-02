# Response to an announced distant real-rate cut

In the [three-equation New Keynesian model with a real-rate rule](three-equation-new-keynesian-model-with-a-real-rate-rule.md),
start from $\epsilon \equiv 0$ and suppose that at date $t$ it is announced that $r_{t+T} = r^n_{t+T} - 1$ for one quarter $T \ge 0$
and $r_s = r^n_s$ otherwise. In the unique solution with $\lim_{j\to\infty}\mathbb{E}_tx_{t+j} = 0$ and bounded inflation,

$$x_{t+k} = \sigma\ \ (0 \le k \le T),\qquad x_{t+k} = 0\ \ (k > T),\qquad
\pi_t = \kappa\sigma\sum_{j=0}^{T}\beta^j = \kappa\sigma\,\frac{1 - \beta^{T+1}}{1 - \beta}.$$

So the output response does not decline with the horizon, and the inflation response increases with $T$, from $\kappa\sigma$
for a current cut to $\kappa\sigma/(1 - \beta)$ as $T \to \infty$. (The source gives the forward solutions and these two end
values; the closed form for a general $T$ is obtained from them by summing the geometric series.)

## Depends on

- [Three-equation New Keynesian model with a real-rate rule](three-equation-new-keynesian-model-with-a-real-rate-rule.md)

## Proof depends on

None.

## Sources

- A. McKay, E. Nakamura and J. Steinsson, "The power of forward guidance revisited", *American Economic Review* 106(10):3133–3158, 2016, <https://doi.org/10.1257/aer.20150063>, Section I: equations (1)–(3), footnotes 5–7, and the discussion of Figures 1–2.
