# Second Ray–Knight theorem for Brownian local time at inverse local time

At the inverse local time $\tau_s = \inf\{t \ge 0 : L_t^0 > s\}$ ($s > 0$), the spatial local-time profiles $(L_{\tau_s}^x)_{x \ge 0}$ and $(L_{\tau_s}^{-x})_{x \ge 0}$ are independent squared Bessel processes of dimension $0$ started at $s$.

Let $(B_t)_{t \ge 0}$ be a standard real Brownian motion with $B_0 = 0$, jointly continuous Tanaka local time $(L_t^y)$, and inverse local time $\tau_s = \inf\{t \ge 0 : L_t^0 > s\}$ at level $0$. Fix $s > 0$. Then the two processes

$$
\bigl(L_{\tau_s}^x\bigr)_{x \ge 0} \qquad \text{and} \qquad \bigl(L_{\tau_s}^{-x}\bigr)_{x \ge 0}
$$

are independent, and each is a **squared Bessel process of dimension $0$** ($\mathrm{BESQ}^0$) starting from $s$, solving the Feller branching SDE

$$
dZ_x = 2\sqrt{Z_x}\, d\beta_x, \qquad Z_0 = s,
$$

with $0$ as an absorbing boundary. In particular, the total occupation time up to $\tau_s$ satisfies $\tau_s = \int_0^\infty (L_{\tau_s}^x + L_{\tau_s}^{-x})\, dx$, linking Ray–Knight theory directly to continuous-state branching processes.

## Depends on

- [Yamada–Watanabe pathwise uniqueness for Hölder-type diffusion coefficients](../../stochastic-differential-equations/yamada-watanabe-pathwise-uniqueness-holder-1-2-d.md)
- [Trotter's theorem on joint continuity of Brownian local time](trotter-jointly-continuous-brownian-local-time.md)
- [Inverse Brownian local time as a $1/2$-stable subordinator](inverse-local-time-as-half-stable-subordinator.md)

## Proof depends on

- [Yamada–Watanabe pathwise uniqueness for Hölder-type diffusion coefficients](../../stochastic-differential-equations/yamada-watanabe-pathwise-uniqueness-holder-1-2-d.md)
- [Trotter's theorem on joint continuity of Brownian local time](trotter-jointly-continuous-brownian-local-time.md)
- [Occupation-times density formula for Brownian motion](occupation-times-density-formula.md)
- [Inverse Brownian local time as a $1/2$-stable subordinator](inverse-local-time-as-half-stable-subordinator.md)

## Sources

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter XI, Section 2, Theorem 2.3 (p. 456).
- F. B. Knight, *Random walks and a sojourn density process of Brownian motion*, Trans. Amer. Math. Soc. 109 (1963), 56–86, [AMS](https://doi.org/10.1090/S0002-9947-1963-0154337-6).
