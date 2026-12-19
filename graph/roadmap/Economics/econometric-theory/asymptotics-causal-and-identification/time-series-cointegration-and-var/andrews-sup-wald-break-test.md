# Andrews sup-Wald test for a break at an unknown date

Under parameter stability, the supremum over trimmed break fractions of the Wald, LM or LR statistic for a one-time change converges to the supremum of a squared tied-down Bessel process, whose quantiles depend only on the dimension and the trimming.

**Setting.** Consider a model with parameters $\beta_t\in\mathbb{R}^p$ (possibly changing) and $\delta$ (stable), estimated by GMM or maximum likelihood. Under $H_0$, $\beta_t=\beta_0$ for all $t$; under the alternative, $\beta_t=\beta_1$ for $t\le\pi T$ and $\beta_t=\beta_2$ for $t>\pi T$. Let $\Pi=[\pi_1,\pi_2]$ with $0<\pi_1<\pi_2<1$; trimming away from $0$ and $1$ is necessary, since the supremum over $(0,1)$ diverges. Let $W_T(\pi)$, $LM_T(\pi)$, $LR_T(\pi)$ be the statistics for a break at $\pi$.

**Theorem (Andrews 1993).** Under $H_0$ and regularity conditions ensuring a functional central limit theorem for partial sums of the scores and uniform convergence of partial-sample Hessians,

$$
\sup_{\pi\in\Pi}W_T(\pi)\xrightarrow{d}\sup_{\pi\in\Pi}\frac{\lVert B_p(\pi)-\pi B_p(1)\rVert^2}{\pi(1-\pi)},
$$

with $B_p$ a $p$-dimensional standard Brownian motion; the same limit holds for $\sup LM_T$ and $\sup LR_T$. The limit depends only on $p$ and $\lambda=\pi_2(1-\pi_1)/(\pi_1(1-\pi_2))$, and the tests have nontrivial power against local alternatives.

## Depends on

- [Linear regression with unknown structural break dates](structural-break-regression-model.md)

## Proof depends on

None.

## Expansion

- Express each statistic as a quadratic form in partial sums of scores up to $o_p(1)$, uniformly in $\pi\in\Pi$.
- Apply the functional central limit theorem and the continuous mapping theorem to the supremum.
- Use a time change to show the limit depends only on $p$ and $\lambda$.

## Sources

- D. W. K. Andrews (1993), [Tests for Parameter Instability and Structural Change With Unknown Change Point](https://doi.org/10.2307/2951764), Econometrica 61(4), 821-856.
