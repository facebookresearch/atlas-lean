# Agmon-Szabo theorem: exact long-time asymptotics of reversible diffusion-influenced reactions

For an isolated pair that associates on contact and dissociates reversibly, the probability of being bound decays at long times as t to the minus three halves in three dimensions, rather than exponentially as rate equations predict.

Let an isolated pair have relative position $r$ outside the contact sphere $|r|=R>0$ in $\mathbb R^3$, with unbound pair density $\rho(r,t)$ diffusing with relative diffusion coefficient $D>0$, and bound-state probability $p(t)$. At contact the flux obeys the back-reaction boundary condition $4\pi R^2D\,\partial_r\rho(R,t)=k_a\rho(R,t)-k_dp(t)$ with intrinsic association and dissociation rates $k_a,k_d>0$, and $p'(t)=k_a\rho(R,t)-k_dp(t)$; initially the pair is bound, $p(0)=1$ and $\rho(\cdot,0)=0$. Let $K_{\mathrm{eq}}=k_a/k_d$.

**Theorem (Agmon and Szabo, 1990).** Under the hypotheses above, the Laplace transform of $p$ is explicit, and as $t\to\infty$:

$$
p(t)\ \sim\ \frac{K_{\mathrm{eq}}}{(4\pi Dt)^{3/2}} .
$$

With the radiation convention the flux impedance at contact is $4\pi DR(1+R\sqrt{s/D})$, the Laplace transform of $p$ contains the term $-K_{\mathrm{eq}}\sqrt{s}/(4\pi D^{3/2})$, and inversion gives the tail. The source also derives generalized equations for many-particle reversible reactions; those are approximate, unlike the exact geminate result stated here.

## Depends on

None.

## Proof depends on

- [Survival probability and Laplace transform of one-dimensional Brownian motion](../../../../Probability/stochastic-processes/stochastic-resetting-and-active-particles/brownian-resetting-capstone/brownian-half-line-survival-laplace-transform.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Geminate diffusion problem outside the contact sphere with back-reaction boundary condition.
2. Reduction of the radial three-dimensional problem to a half-line problem and its Laplace-domain solution.
3. Small-s expansion of the bound-state transform and inversion to the t^(-3/2) tail.
4. Approximate generalized equations for many-particle reversible reactions.

## Sources

- [N. Agmon and A. Szabo, *Theory of reversible diffusion-influenced reactions*, Journal of Chemical Physics 92 (1990), 5270-5284.](https://doi.org/10.1063/1.458533)
