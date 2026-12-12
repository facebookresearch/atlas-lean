# Hellwig aggregation of information in competitive markets

In a CARA-normal asset market with diverse private signals and random supply, a linear noisy rational expectations equilibrium exists; in the large-market limit the price aggregates signals into an explicit statistic and becomes fully revealing as supply noise vanishes.

**Setting.** A riskless asset has price $1$ and a risky asset pays $\theta\sim N(\bar\theta,1/\tau_\theta)$. Trader $i$ observes $y_i=\theta+\varepsilon_i$, the $\varepsilon_i\sim N(0,1/\tau_\varepsilon)$ i.i.d. and independent of $\theta$, and has CARA utility with absolute risk aversion $a>0$. Per-capita supply is $z\sim N(\bar z,1/\tau_z)$, independent of everything else. All precisions $\tau_\theta,\tau_\varepsilon,\tau_z$ are positive. With $n$ traders, each takes into account that her own signal affects the price; the large market is the limit $n\to\infty$, in which $\frac{1}{n}\sum_i y_i\to\theta$.

**Theorem (Hellwig 1980).** For each $n$ there is an equilibrium with a price that is linear in the signals and the supply, and as $n\to\infty$ it converges to the large-market equilibrium

$$
P=\frac{\tau_\theta\bar\theta+(\tau_\varepsilon+\tau_\xi)\,\xi-a\bar z}{\tau_\theta+\tau_\varepsilon+\tau_\xi},\qquad \xi=\theta-\frac{a}{\tau_\varepsilon}(z-\bar z),\qquad \tau_\xi=\frac{\tau_\varepsilon^2\tau_z}{a^2}.
$$

In this equilibrium the price is informationally equivalent to $\xi$, and

$$
\operatorname{Var}(\theta\mid P)=\frac{1}{\tau_\theta+\tau_\xi}\longrightarrow 0\qquad\text{as }\tau_z\to\infty,
$$

so prices become fully revealing as supply noise vanishes, while for every finite $\tau_z$ private signals keep positive value.

## Expansion

- Conjecture a linear price informationally equivalent to $\xi$ and compute each trader's posterior precision $\tau_\theta+\tau_\varepsilon+\tau_\xi$ and posterior mean.
- Substitute CARA demands $\tau_i(\mathbb{E}_i\theta-P)/a$ into market clearing and integrate signals to verify the displayed price and the precision $\tau_\xi$.
- For finite $n$, solve the analogous fixed point with each trader's own signal entering the price, and show convergence of coefficients as $n\to\infty$.
- Read off the conditional variance and its limit as $\tau_z\to\infty$.

## Depends on

- [Noisy rational expectations price function](noisy-ree-price-function.md)

## Proof depends on

None.

## Sources

- Hellwig, M. F. (1980). [On the aggregation of information in competitive markets, *Journal of Economic Theory* 22, 477-498](https://doi.org/10.1016/0022-0531(80)90056-3).
