# Gray–Greenhalgh–Hu–Mao–Pan threshold for the stochastic differential equation SIS model

For the SIS model whose transmission coefficient is perturbed by white noise of intensity $\sigma$, the stochastic reproduction number $R_0^S=R_0-\sigma^2N^2/(2(\mu+\gamma))$ governs the dynamics: infection dies out exponentially when $R_0^S<1$ and noise is moderate, and persists when $R_0^S>1$.

Let $N>0$, $\beta,\mu,\gamma,\sigma>0$, $R_0=\beta N/(\mu+\gamma)$, and let $I(t)$ solve the Itô equation $dI=I\bigl[(\beta N-\mu-\gamma-\beta I)\,dt+\sigma(N-I)\,dB(t)\bigr]$ with $I(0)\in(0,N)$ and a standard Brownian motion $B$. Let $R_0^S=R_0-\frac{\sigma^2N^2}{2(\mu+\gamma)}$ and

**Theorem (Gray, Greenhalgh, Hu, Mao and Pan, 2011).** Under the hypotheses above, there is a unique global solution with $I(t)\in(0,N)$ for all $t\ge 0$ almost surely; if $R_0^S<1$ and $\sigma^2<\beta/N$ then almost surely $\limsup_{t\to\infty}\frac1t\ln I(t)\le\beta N-\mu-\gamma-\tfrac12\sigma^2N^2<0$; and if $R_0^S>1$ then almost surely

$$
\liminf_{t\to\infty}I(t)\le\xi\le\limsup_{t\to\infty}I(t),\qquad \xi=\frac{1}{\sigma^2}\Bigl(\sqrt{\beta^2-2\sigma^2(\mu+\gamma)}-(\beta-\sigma^2N)\Bigr)\in(0,N),
$$

and in this case the solution has a unique stationary distribution; extinction also holds when $\sigma^2>\max\{\beta/N,\ \beta^2/(2(\mu+\gamma))\}$, with $\limsup\frac1t\ln I(t)\le\frac{\beta^2}{2\sigma^2}-\mu-\gamma<0$.

## Depends on

None.

## Proof depends on

- [Itô's formula](../../../../Probability/stochastic-calculus/it-s-formula/ito-formula.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Global positive solution in $(0,N)$ via a Lyapunov-type function and Itô's formula.
2. Extinction from Itô's formula applied to $\ln I$ and the strong law for Brownian motion.
3. Persistence around $\xi$ when $R_0^S>1$ and existence of a stationary distribution.

## Sources

- [A. Gray, D. Greenhalgh, L. Hu, X. Mao and J. Pan, *A Stochastic Differential Equation SIS Epidemic Model*, SIAM Journal on Applied Mathematics 71 (2011), 876-902](https://doi.org/10.1137/10081856X)
