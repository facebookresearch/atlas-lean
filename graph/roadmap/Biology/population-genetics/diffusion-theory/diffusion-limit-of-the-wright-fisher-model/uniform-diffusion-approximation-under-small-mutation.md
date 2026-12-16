# Uniform-in-time diffusion approximation of the Wright–Fisher model as mutation vanishes

For an integer $M \ge 1$ and $0 \le u, v \le 1$, let $X^{(M,u,v)}$ be the neutral Wright–Fisher chain on $I_M = \{i/M : i = 0, 1, \dots, M\}$ with mutation probabilities $u$ for $A_1 \to A_2$ and $v$ for $A_2 \to A_1$, whose transition from $i/M$ is to $j/M$ with probability $\binom{M}{j} p_i^{\,j}(1 - p_i)^{M - j}$, $p_i = (1 - u)\frac{i}{M} + v\bigl(1 - \frac{i}{M}\bigr)$, and let $Y^{(M,u,v)}$ be its approximating diffusion on $I = [0, 1]$, with backward operator $\frac{x(1 - x)}{2M}\frac{d^2}{dx^2} + \bigl(-ux + v(1 - x)\bigr)\frac{d}{dx}$, that is, $Y^{(M,u,v)}_t = Z_{t/M}$ for the [Wright–Fisher diffusion with mutation](../neutral-wright-fisher-martingale-problem/well-posedness-of-the-mutation-martingale-proble.md) $Z$ with $\theta_1 = 2Mv$ and $\theta_2 = 2Mu$. Write $\mathbb{E}_x$ for expectation with both processes started at $x$. Then for every continuous function $f$ on $I$,

$$\mathbb{E}_x\bigl[f(X^{(M,u,v)}_n)\bigr] - \mathbb{E}_x\bigl[f(Y^{(M,u,v)}_n)\bigr] \to 0$$

as $M \to \infty$, $u \to 0+$ and $v \to 0+$, uniformly over $n = 0, 1, 2, \dots$ and $x \in I_M$: for every $\varepsilon > 0$ there are $M_0$ and $\delta > 0$ such that the difference has absolute value less than $\varepsilon$ whenever $M \ge M_0$, $0 \le u < \delta$, $0 \le v < \delta$, $n \ge 0$ and $x \in I_M$.

## Remarks

The mutation probabilities need not be of order $1/M$, as they must be for a limit diffusion that does not depend on $M$. It says nothing of the error at given values of the parameters, which the [Ethier–Norman error bound](ethier-norman-error-bound.md) estimates for functions with six continuous derivatives.

## Proof sketch

For $f$ with six continuous derivatives, the right side of the [Ethier–Norman error bound](ethier-norman-error-bound.md) does not depend on $n$ or $x$, and it tends to $0$ as $M \to \infty$ and $\max(u, v) \to 0$, since $\theta < 2$. A continuous function on $I$ is a uniform limit of [polynomials](../wright-fisher-semigroup-and-moment-duality/dense-polynomial-functions.md), and replacing $f$ by $g$ changes each expectation by at most the maximum of $|f - g|$ on $I$.

## Depends on

- [Well-posedness of the Wright–Fisher martingale problem with mutation](../neutral-wright-fisher-martingale-problem/well-posedness-of-the-mutation-martingale-proble.md)

## Proof depends on

- [Ethier–Norman error bound for the diffusion approximation of the Wright–Fisher model](ethier-norman-error-bound.md)
- [Weierstrass approximation theorem on the unit interval](../wright-fisher-semigroup-and-moment-duality/dense-polynomial-functions.md)

## Sources

- S. N. Ethier and M. F. Norman, "Error estimate for the diffusion approximation of the Wright–Fisher model", *Proceedings of the National Academy of Sciences USA* 74 (1977), 5096–5098, <https://doi.org/10.1073/pnas.74.11.5096>: Eq. 6 (p. 5096) and its proof from the Theorem (p. 5097).
