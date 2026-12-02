# Incomplete specialization when trade costs are high

In the setting of the [trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md), with $0 < L < H$, fix the populations $N^R, N^P$, the income distributions $G^R, G^P$, the technologies $f_q, c_q$ and the tastes $\theta_q$, and let the shipping costs $t_L, t_H > 0$ vary, with $\lambda_q = e^{-t_qq/\theta_q}$.

**Theorem.** There is $c \in (0, 1)$, depending only on the fixed data, such that whenever $\lambda_L < c$ and $\lambda_H < c$ (that is, $t_L$ and $t_H$ are large enough), a trade equilibrium with incomplete specialization exists, and it is unique.

**Proof.** Write $z_q = x_q/(1 + \lambda_q)$, so $x_q/2 < z_q \le x_q$. For a country $k$, by the proof of the [unique autarky equilibrium](unique-autarky-equilibrium-with-two-qualities.md) applied with break-even sales $z_q$, population $N = N^k$ and distribution $G^k$, the positive solution of the country-$k$ equations is $\tilde n^k_L = t^kN^k/z_L$, $\tilde n^k_H = (1 - t^k)N^k/z_H$, where $t^k \in (0, 1)$ is the unique zero of $h(t) = \mathbb E^k[r_L(y; t)] - t = (1 - t) - \mathbb E^k[r_H(y; t)]$, with $r_L = a\phi_L/(a\phi_L + b\phi_H)$, $r_H = 1 - r_L$, $a = (tN/z_L)^{\theta_L}$ and $b = ((1 - t)N/z_H)^{\theta_H}$.

*Bounds uniform in $\lambda$.* Let

$$g_L(y) = \frac{(N/x_L)^{\theta_L}\phi_L(y)}{(N/x_L)^{\theta_L}\phi_L(y) + (2N/x_H)^{\theta_H}\phi_H(y)}, \qquad g_H(y) = \frac{(N/x_H)^{\theta_H}\phi_H(y)}{(2N/x_L)^{\theta_L}\phi_L(y) + (N/x_H)^{\theta_H}\phi_H(y)},$$

positive functions that do not depend on $\lambda$, and $\gamma_q = \mathbb E^k[g_q] > 0$. For $t \le 1/2$: $a \ge t^{\theta_L}(N/x_L)^{\theta_L}$, $a \le (N/(2z_L))^{\theta_L} \le (N/x_L)^{\theta_L}$ and $b \le (N/z_H)^{\theta_H} \le (2N/x_H)^{\theta_H}$, so $r_L \ge t^{\theta_L}g_L$ and $\mathbb E^k[r_L]/t \ge t^{\theta_L - 1}\gamma_L$. For $t \ge 1/2$: $b \ge (1 - t)^{\theta_H}(N/x_H)^{\theta_H}$, $b \le (N/x_H)^{\theta_H}$ and $a \le (N/z_L)^{\theta_L} \le (2N/x_L)^{\theta_L}$, so $\mathbb E^k[r_H]/(1 - t) \ge (1 - t)^{\theta_H - 1}\gamma_H$. Put

$$\sigma^k = \min\bigl(1/2, \gamma_L^{1/(1 - \theta_L)}, \gamma_H^{1/(1 - \theta_H)}\bigr) > 0.$$

Since $\theta_q < 1$, for $0 < t < \sigma^k$ we get $\mathbb E^k[r_L]/t > 1$, so $h(t) > 0$; and for $1 - \sigma^k < t < 1$ we get $\mathbb E^k[r_H]/(1 - t) > 1$, so $h(t) < 0$. Hence $\sigma^k \le t^k \le 1 - \sigma^k$, for every $\lambda_L, \lambda_H \in (0, 1)$.

*Conclusion.* Let $\sigma = \min(\sigma^R, \sigma^P)$ and $c = \sigma\min(N^R/N^P, N^P/N^R) \in (0, 1)$. Since both countries use the same $z_q$,

$$\frac{\tilde n^R_L}{\tilde n^P_L} = \frac{t^RN^R}{t^PN^P} \in \Bigl[\sigma\frac{N^R}{N^P}, \frac{1}{\sigma}\frac{N^R}{N^P}\Bigr], \qquad \frac{\tilde n^R_H}{\tilde n^P_H} = \frac{(1 - t^R)N^R}{(1 - t^P)N^P} \in \Bigl[\sigma\frac{N^R}{N^P}, \frac{1}{\sigma}\frac{N^R}{N^P}\Bigr],$$

and both intervals lie in $[c, 1/c]$. So if $\lambda_q < c$ for both $q$, then $\lambda_q < \tilde n^R_q/\tilde n^P_q < 1/\lambda_q$, and part 2 of the [trade-equilibrium theorem](trade-equilibrium-with-incomplete-specialization.md) gives existence and uniqueness.

## Depends on

- [Trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md)

## Proof depends on

- [Trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md)
- [Unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section IV, the positivity condition after (16) on p. 738 ("always satisfied when $\lambda_q$ is close to zero"; "a trade equilibrium with incomplete specialization always exists when transport costs are sufficiently high"), and the first sentence of Proposition 2 on p. 740 ("If trade costs are sufficiently high, there exists a unique trade equilibrium in which each country produces both high- and low-quality differentiated products"). The published text states the result with the remark on $\lambda_q$ near zero; the uniform bounds above are this page's. Read in the published version.
