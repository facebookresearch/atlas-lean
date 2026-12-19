# Wonham filter for a finite-state Markov chain observed in white noise

For a finite-state Markov chain observed in white noise, the vector of conditional state probabilities solves a closed finite system of stochastic differential equations, an exact nonlinear filter.

**Theorem (Wonham filter).** Let $X$ be a continuous-time Markov chain on $\{1,\dots,N\}$ with rate matrix $Q$ and initial law $p_0$, let $h\in\mathbb R^N$, $\sigma>0$, and let $Y_t=\int_0^th(X_s)\,ds+\sigma W_t$ with $W$ a standard Brownian motion independent of $X$. Then $p_t(i)=P(X_t=i\mid\mathcal Y_t)$ satisfies

$$
dp_t=Q^\top p_t\,dt+\sigma^{-2}\big(\operatorname{diag}(h)-(h^\top p_t)I\big)p_t\,\big(dY_t-(h^\top p_t)\,dt\big),
$$

with $p_0$ given. The solution stays in the probability simplex, and the unnormalized version $d\rho_t=Q^\top\rho_t\,dt+\sigma^{-2}\operatorname{diag}(h)\rho_t\,dY_t$ is linear with $p_t=\rho_t/\mathbf 1^\top\rho_t$.

## Expansion

This is the Kushner–Stratonovich equation for a finite-state signal: the generator acts on indicator functions as $Q$, and $\pi_t(h\mathbf 1_i)-\pi_t(h)\pi_t(\mathbf 1_i)=(h_i-h^\top p_t)p_t(i)$. The unnormalized form is the Zakai equation. A good expansion adds pages for the generator of a finite Markov chain, the specialization of the filtering equations, and invariance of the simplex.

## Depends on

- [Hidden Markov model](../../probabilistic-graphical-models/hidden-markov-models/hmm.md)
- [The forward algorithm computes the likelihood](../../probabilistic-graphical-models/hidden-markov-models/likelihood-eq-sum-forward.md)

## Proof depends on

- [Hidden Markov model](../../probabilistic-graphical-models/hidden-markov-models/hmm.md)
- [Kushner-Stratonovich equation for the normalized nonlinear filter](kushner-stratonovich-equation.md)
- [Zakai equation for the unnormalized conditional distribution](zakai-equation-for-the-unnormalized-filter.md)

## Sources

- W. M. Wonham, *Some applications of stochastic differential equations to optimal nonlinear filtering*, Journal of the SIAM Series A Control 2(3):347-369, 1964. Section 3 (filtering of a Markov chain). <https://doi.org/10.1137/0302028>
