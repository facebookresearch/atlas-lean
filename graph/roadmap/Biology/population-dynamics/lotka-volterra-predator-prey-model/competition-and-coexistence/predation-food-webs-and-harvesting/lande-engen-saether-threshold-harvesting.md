# Lande-Engen-Saether optimal threshold harvesting of fluctuating populations with extinction risk

For a population following a diffusion with an extinction boundary, harvesting everything above a threshold yields expected cumulative harvest given by the scale function, and the best threshold is where the drift changes sign.

Let $dX_t = \mu(X_t)\,dt + \sigma(X_t)\,dW_t$ on $(0, \infty)$ with $\mu, \sigma$ locally Lipschitz, $\sigma > 0$, a unique $K > 0$ with $\mu > 0$ on $(0, K)$ and $\mu < 0$ on $(K, \infty)$, and extinction at $0$ reached with probability one; let $s(x) = \int_{x_0}^x\exp\bigl(-\int_{x_0}^y 2\mu/\sigma^2\bigr)dy$ be the scale function, assumed finite at $0$. Threshold harvesting at level $c$ removes everything above $c$ (reflection at $c$), and $Y_c(x)$ is the expected cumulative harvest until extinction from $X_0 = x$.

**Theorem (Lande, Engen and Saether, 1995).** For $0 < x \le c$,

$$
Y_c(x) = \frac{s(x) - s(0)}{s'(c)}, \qquad Y_c(x) = x - c + Y_c(c) \ \ (x > c),
$$

so, among threshold strategies, the threshold maximizing expected cumulative yield from any $x \le K$ is $c^* = K$, the minimizer of $s'$ (since $(\ln s')' = -2\mu/\sigma^2$ changes sign from negative to positive at $K$). Lande, Engen and Saether argue that threshold harvesting is optimal more generally; that extension requires a specification of admissible controls and is not part of this statement.

## Depends on

None.

## Proof depends on

- [Itô's formula](../../../../../Probability/stochastic-calculus/it-s-formula/ito-formula-for-ito-processes-with-bounded-coeff.md)
- [Optional stopping theorem](../../../../../Probability/martingales/optional-stopping-theorem/integral-stopped-value-at-top-mono-of-un.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Diffusion models of fluctuating populations with an extinction boundary, the scale function and reflected processes.
2. Expected cumulative harvest of threshold strategies via the boundary-value problem for the generator.
3. Optimization over the threshold family via the minimum of the scale density.

## Sources

- [R. Lande, S. Engen and B.-E. Saether, *Optimal harvesting of fluctuating populations with a risk of extinction*, Amer. Nat. 145 (1995), 728-745](https://doi.org/10.1086/285765)
