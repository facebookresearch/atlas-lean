# Moment formula for implied volatility at extreme strikes

For options on a nonnegative underlying $S_T$ with forward price $0 < E[S_T] < \infty$, the slope
$\beta_R = \limsup_{x \to \infty} V(x)/|x|$ of the implied total variance $V$ in log-moneyness $x$ lies in $[0, 2]$ and is
determined by the number of finite moments of $S_T$:
$\sup\{p : E[S_T^{1+p}] < \infty\} = \frac{1}{2\beta_R} + \frac{\beta_R}{8} - \frac12$ (with $1/0 = \infty$). Symmetrically,
the small-strike slope $\beta_L$ is determined by $\sup\{q : E[S_T^{-q}] < \infty\}$ through the same formula. No model is
assumed beyond the forward measure.

## Idea

Out-of-the-money call prices decay like $K^{-p}$ when $S_T$ has a moment of order $1 + p$, while the Black–Scholes price
with total variance $\beta|x|$ decays like $e^{-x f_-(\beta)/2}$ with $f_-(\beta) = 1/\beta + \beta/4 - 1$. Comparing the two
rates gives the slope, and spanning the power payoff $S_T^{1+p}$ by calls gives the converse. In particular the implied
volatility cannot grow faster than $\sqrt{2|x|/T}$ in the wings, the slope is $0$ exactly when all moments exist, and the
formula turns tail slopes observed in option data into moment conditions on models.

## Statements

- [Moment formula at large strikes](moment-formula-large-strikes.md)
- [Moment formula at small strikes](moment-formula-small-strikes.md)
- [Moment bounds on call and put prices](call-and-put-price-moment-bounds.md): used in the proofs

## Background

- [Implied total variance](../implied-total-variance/README.md)

## Sources

- R. W. Lee, "The moment formula for implied volatility at extreme strikes", *Mathematical Finance* 14(3):469–480, 2004, <https://doi.org/10.1111/j.0960-1627.2004.00200.x>, Sections 2–3. The text read is the author's accepted manuscript dated August 11, 2003 and marked "Forthcoming in Mathematical Finance".
