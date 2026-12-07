# Moment formula at large strikes

Let $T > 0$, let $B_0 > 0$ be the price of the zero-coupon bond maturing at $T$, and let $S_T$ be a nonnegative random
variable on a probability space with measure $P$ (the $T$-forward measure, expectation $E$), with
$0 < F_0 := E[S_T] < \infty$. Call and put prices are $C(K) = B_0E(S_T - K)^{+}$ and $P(K) = B_0E(K - S_T)^{+}$ for
$K > 0$. For log-moneyness $x = \log(K/F_0)$ let $V(x)$ be the
[implied total variance](../implied-total-variance/implied-total-variance.md) of the normalized call price $C(F_0e^{x})/(B_0F_0)$ at log-moneyness $x$;
then $V(x) = T\,I(x)^2$, where $I(x)$ is the Black implied volatility of the call with strike
$F_0e^{x}$ and maturity $T$.

Let $\tilde p = \sup\{p : E[S_T^{1+p}] < \infty\}$ and $\beta_R = \limsup_{x \to \infty} V(x)/|x|$. Then
$\beta_R \in [0, 2]$ and

$$
\tilde p = \frac{1}{2\beta_R} + \frac{\beta_R}{8} - \frac12, \qquad\text{with } 1/0 := \infty;
$$

equivalently $\beta_R = 2 - 4\bigl(\sqrt{\tilde p^{2} + \tilde p} - \tilde p\bigr)$, read as $0$ when $\tilde p = \infty$.

## Depends on

- [Implied total variance](../implied-total-variance/implied-total-variance.md)

## Proof depends on

- [Moment bounds on call and put prices](call-and-put-price-moment-bounds.md)
- [Dominated convergence for nonnegative functions](../../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Tonelli's theorem for lower integrals](../../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md)

## Sources

- R. W. Lee, "The moment formula for implied volatility at extreme strikes", *Mathematical Finance* 14(3):469–480, 2004, <https://doi.org/10.1111/j.0960-1627.2004.00200.x>: Section 2 (forward measure, $C(K)$ and $P(K)$), Section 3 (definitions (3.1)–(3.3) of moneyness and implied volatility with $C_{BS}(x, \sigma) = B_0(F_0\Phi(d_+) - K(x)\Phi(d_-))$, $d_\pm = -x/(\sigma\sqrt T) \pm \sigma\sqrt T/2$, so that $C_{BS}(x, \sigma) = B_0F_0\,\mathrm{BS}(x, \sigma^2T)$), Lemma 3.1 and Theorem 3.2 (the moment formula, part 1) with its proof. The text read is the author's accepted manuscript dated August 11, 2003, marked "Forthcoming in Mathematical Finance"; it was not compared with the typeset version.
