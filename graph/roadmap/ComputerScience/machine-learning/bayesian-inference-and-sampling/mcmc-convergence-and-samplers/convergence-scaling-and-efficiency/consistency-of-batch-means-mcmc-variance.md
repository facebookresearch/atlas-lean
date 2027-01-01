# Consistency of batch means and spectral variance estimators in MCMC

Batch means and spectral variance estimators of the asymptotic variance of MCMC averages are strongly consistent for Harris ergodic chains satisfying a strong invariance principle, when batch sizes grow at suitable rates.

**Theorem (Flegal–Jones).** Let $(X_k)$ be a Harris ergodic Markov chain with invariant law $\pi$, let $f\in L^2(\pi)$, and suppose $f(X_k)$ satisfies a strong invariance principle: there are a Brownian motion $B$ and $\sigma_f^2>0$ with

$$
\Bigl|\sum_{k=1}^{n}(f(X_k)-\pi f)-\sigma_fB(n)\Bigr|=O(\gamma(n))\quad\text{almost surely},
$$

for a nonnegative increasing $\gamma$ with $\gamma(n)=o(\sqrt n)$. Split $X_1,\dots,X_n$ into $a_n=\lfloor n/b_n\rfloor$ full batches of size $b_n$, discarding the rest, and let $\hat\sigma^2_{BM}=\frac{b_n}{a_n-1}\sum_{j=1}^{a_n}(\bar Y_j-\bar Y)^2$, with $\bar Y_j$ the batch means and $\bar Y$ their average. If $b_n\to\infty$, $a_n\to\infty$, $b_n^{-1}\gamma(n)^2\log n\to0$ and there is $c\ge1$ with $\sum_n(b_n/n)^c<\infty$, then $\hat\sigma^2_{BM}\to\sigma_f^2$ almost surely. Overlapping batch means and spectral variance estimators with suitable lag windows are strongly consistent under analogous conditions.

Strong invariance principles hold, for example, for polynomially or geometrically ergodic chains with appropriate moments of $f$, so the conditions are checkable through drift conditions.

## Expansion

State strong invariance principles and their sufficient conditions via geometric or polynomial ergodicity and moment bounds. Prove consistency of batch means for Brownian motion itself, using Lévy's modulus of continuity and the summability condition on $b_n/n$ for almost-sure convergence of the batch sample variance. Transfer to the chain using the coupling error $O(\gamma(n))$ and the rate condition $b_n^{-1}\gamma(n)^2\log n\to0$. Treat overlapping batches and lag-window estimators as quadratic forms in the same Brownian increments.

## Depends on

- [Harris recurrence on a general state space](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/harris-recurrence-general-state-space.md)

## Proof depends on

- [Harris recurrence on a general state space](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/harris-recurrence-general-state-space.md)
- [Meyn–Tweedie geometric ergodicity theorem](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/meyn-tweedie-geometric-ergodicity.md)

## Sources

- J. M. Flegal and G. L. Jones, *Batch means and spectral variance estimators in Markov chain Monte Carlo*, Annals of Statistics 38(2) (2010), 1034–1070, <https://doi.org/10.1214/09-AOS735>.
