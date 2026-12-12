# Wald exponential martingale and Laplace transforms of Wiener DDM first-passage times

Applying optional stopping to Wald's exponential martingale for the two-boundary Wiener drift–diffusion process yields closed-form joint Laplace transforms for upper- and lower-boundary first-passage times.

**Theorem.** Consider the two-boundary Wiener diffusion decision process $X_t = z + v t + s W_t$ with boundary separation $a > 0$, interior start $z \in (0, a)$, diffusion scale $s > 0$, drift $v \in \mathbb{R}$, and first exit time $T = \inf\{t \ge 0 : X_t \notin (0, a)\}$. For every $\theta > 0$, define $\gamma(\theta) = \sqrt{v^2 + 2\theta s^2} / s^2 > 0$. Then the joint Laplace transforms on the two absorbing boundaries are

$$
\mathbb{E}\bigl[e^{-\theta T}\mathbf{1}_{X_T = a}\bigr] = e^{v(a - z)/s^2}\,\frac{\sinh(\gamma(\theta) z)}{\sinh(\gamma(\theta) a)},
$$

$$
\mathbb{E}\bigl[e^{-\theta T}\mathbf{1}_{X_T = 0}\bigr] = e^{-v z / s^2}\,\frac{\sinh(\gamma(\theta)(a - z))}{\sinh(\gamma(\theta) a)}.
$$

In particular, at the unbiased midpoint $z = a/2$ with $\tilde{z} = va / (2s^2)$, the total decision-time Laplace transform simplifies to

$$
\mathbb{E}\bigl[e^{-\theta T}\bigr] = \frac{\cosh(\tilde{z})}{\cosh\!\bigl(\gamma(\theta) a / 2\bigr)}.
$$

**Derivation.** For each $\lambda \in \mathbb{R}$, the exponential process

$$
M_t(\lambda) = \exp\!\left(\lambda(X_t - z) - \Bigl(\lambda v + \frac{1}{2}\lambda^2 s^2\Bigr)t\right)
$$

is a continuous martingale with $M_0(\lambda) = 1$. Choosing the two distinct real roots $\lambda_{\pm} = -v/s^2 \pm \gamma(\theta)$ of $\lambda v + \frac{1}{2}\lambda^2 s^2 = \theta > 0$ makes $M_{t \wedge T}(\lambda_{\pm})$ bounded on $[0, \infty)$ (since $X_{t \wedge T} \in [0, a]$ and $e^{-\theta(t \wedge T)} \le 1$). Optional stopping and dominated convergence as $t \to \infty$ give two linear equations in $L_{\mathrm{up}}(\theta)$ and $L_{\mathrm{lo}}(\theta)$, whose unique solution yields the stated hyperbolic ratios.

## Depends on

- [Two-boundary Wiener diffusion decision process](../../brain-and-cognitive-science/decisions/wiener-diffusion-decision-process.md)
- [Optional stopping at bounded stopping times for right-continuous martingales](../../../../../../Probability/martingales/stopping-times-and-martingale-problems/optional-stopping-bounded-right-continuous.md)

## Proof depends on

- [Two-boundary Wiener diffusion decision process](../../brain-and-cognitive-science/decisions/wiener-diffusion-decision-process.md)
- [Optional stopping at bounded stopping times for right-continuous martingales](../../../../../../Probability/martingales/stopping-times-and-martingale-problems/optional-stopping-bounded-right-continuous.md)

## Sources

- A. N. Borodin and P. Salminen, *Handbook of Brownian Motion: Facts and Formulae*, 2nd ed., Birkhäuser, 2002, Part II, §2.3. <https://doi.org/10.1007/978-3-0348-8163-0>
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer, 1991, Ch. 3, §3.5C. <https://doi.org/10.1007/978-1-4612-0949-2>
- D. J. Navarro and I. G. Fuss, "Fast and accurate calculations for first-passage times in Wiener diffusion models," *Journal of Mathematical Psychology* 53(4) (2009), 222–230. <https://doi.org/10.1016/j.jmp.2009.02.003>
