# An exponential martingale recovers the compensated test

Let $X$ be an adapted càdlàg process in a metric state space $E$, with filtration $(\mathcal F_t)$. Let $g,h:E\to\mathbb R$ be bounded Borel functions with $g(x)\geq c>0$ on $E$. Suppose

$$Z_t=\frac{g(X_t)}{g(X_0)}\exp\!\left(-\int_0^t\frac{h}{g}(X_r)\,dr\right)$$

is an $(\mathcal F_t)$-martingale. Then the additive compensated process

$$g(X_t)-g(X_0)-\int_0^t h(X_r)\,dr$$

is an $(\mathcal F_t)$-martingale. This is a criterion for one test pair $(g,h)$ in a martingale problem; it does not assume the process is Markov or a solution for any other pair.

## Depends on

- [Martingale problems](martingale-problems-generic-definition.md)

## Proof

Put $k=h/g$, $U_t=\exp(\int_0^t k(X_r)\,dr)$, and $Y_t=g(X_0)Z_t$. On $[0,T]$, the right-endpoint grid approximation of the right-continuous $X$ makes $(r,\omega)\mapsto X_r(\omega)$ measurable for the product of the Borel sets of $[0,T]$ and $\mathcal F_T$. Thus the bounded Borel $k$ gives a jointly measurable integrand and, taking $T=t$, $U_t$ is $\mathcal F_t$-measurable. The function $U$ is pathwise absolutely continuous, with $U_t-U_s=\int_s^t U_r k(X_r)\,dr$. The bounded initial multiplier makes $Y$ a martingale, and $U_tY_t=g(X_t)$.

Fix $0\leq s\leq t$ and $A\in\mathcal F_s$. The increment of the product is

$$U_tY_t-U_sY_s=U_s(Y_t-Y_s)+\int_s^t Y_t U_r k(X_r)\,dr.$$

After multiplication by $\mathbf 1_A$, the first term has expectation zero since $\mathbf 1_AU_s$ is bounded and $\mathcal F_s$-measurable. Fubini applies to the second term: $Y_t$, $U_r$, and $k(X_r)$ are bounded on this finite time interval. For each $r$ in the integral, $\mathbf 1_A U_r k(X_r)$ is bounded and $\mathcal F_r$-measurable, so $\mathbb E[Y_t\mid\mathcal F_r]=Y_r$ replaces $Y_t$ by $Y_r$ inside the expectation. Now $U_rY_r k(X_r)=h(X_r)$. Thus

$$\mathbb E\bigl[\mathbf 1_A\bigl(g(X_t)-g(X_s)\bigr)\bigr]=\mathbb E\left[\mathbf 1_A\int_s^t h(X_r)\,dr\right].$$

This event identity, adaptedness, and integrability yield the stated martingale. All tests are at deterministic times, with no optional-stopping argument.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://doi.org/10.1002/9780470316658>, Chapter 4, Lemma 3.2, pp. 174–176: the converse from (3.6) to (3.1).
