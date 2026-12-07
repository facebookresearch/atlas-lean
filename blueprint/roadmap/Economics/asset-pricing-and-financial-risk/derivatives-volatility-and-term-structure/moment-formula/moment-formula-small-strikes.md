# Moment formula at small strikes

Let $T > 0$, let $B_0 > 0$ be the price of the zero-coupon bond maturing at $T$, and let $S_T$ be a nonnegative random
variable on a probability space with measure $P$ (the $T$-forward measure, expectation $E$), with
$0 < F_0 := E[S_T] < \infty$. Call and put prices are $C(K) = B_0E(S_T - K)^{+}$ and $P(K) = B_0E(K - S_T)^{+}$ for
$K > 0$. For log-moneyness $x = \log(K/F_0)$ let $V(x)$ be the
[implied total variance](../implied-total-variance/implied-total-variance.md) of the normalized call price $C(F_0e^{x})/(B_0F_0)$ at log-moneyness $x$;
then $V(x) = T\,I(x)^2$, where $I(x)$ is the Black implied volatility of the call with strike
$F_0e^{x}$ and maturity $T$.

Let $\tilde q = \sup\{q : E[S_T^{-q}] < \infty\}$, with $S_T^{-q} = \infty$ on $\{S_T = 0\}$, and
$\beta_L = \limsup_{x \to -\infty} V(x)/|x|$. Then $\beta_L \in [0, 2]$ and

$$
\tilde q = \frac{1}{2\beta_L} + \frac{\beta_L}{8} - \frac12, \qquad\text{with } 1/0 := \infty;
$$

equivalently $\beta_L = 2 - 4\bigl(\sqrt{\tilde q^{2} + \tilde q} - \tilde q\bigr)$, read as $0$ when $\tilde q = \infty$.

## Depends on

- [Implied total variance](../implied-total-variance/implied-total-variance.md)

## Proof depends on

- [Moment bounds on call and put prices](call-and-put-price-moment-bounds.md)
- [Put–call parity for Black–Scholes prices](../../part-01/black-scholes-put-price-parity-and-bounds/black-scholes-put-call-parity.md)

The source's proof works with the put form of the implied volatility. Since $(s - K)^{+} - (K - s)^{+} = s - K$, the model prices satisfy $C(K) - P(K) = B_0(F_0 - K)$; the Black prices with spot $B_0F_0$ and discount factor $B_0$ satisfy the same identity at every volatility by the parity page, so a volatility reproduces $P(K)$ exactly when it reproduces $C(K)$, and the put form gives the same $V(x)$.
- [Tonelli's theorem for lower integrals](../../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md)

## Sources

- R. W. Lee, "The moment formula for implied volatility at extreme strikes", *Mathematical Finance* 14(3):469–480, 2004, <https://doi.org/10.1111/j.0960-1627.2004.00200.x>: Lemma 3.3 and Theorem 3.4 (the moment formula, part 2) with its proof, using the put form (3.3) of the implied volatility. The text read is the author's accepted manuscript.
