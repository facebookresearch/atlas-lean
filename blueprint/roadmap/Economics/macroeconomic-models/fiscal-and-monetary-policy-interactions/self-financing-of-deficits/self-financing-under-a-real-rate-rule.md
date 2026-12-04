# Self-financing under a real-rate rule

In the [New Keynesian economy with finite lives and public debt](new-keynesian-economy-with-finite-lives-and-public-debt.md), suppose $\omega < 1$, $\tau_y > 0$
and $D = D_{ss}/Y_{ss} > 0$. Replace the neutral monetary policy by the real-rate rule $r_t = \varphi y_t$ with $\varphi \in [-1/\sigma, \tau_y/(\beta D))$, where $\sigma > 0$ is the
intertemporal elasticity of substitution. Write

$$c = \frac{(1-\beta\omega)(1-\omega)}{\beta\omega},\qquad T = \tau_y - \beta\varphi D > 0 .$$

Under the baseline fiscal rule with $\tau_d \in (0, 1)$, the source's reduced system for expected paths, taken here as given, is

$$\mathbb{E}_t\begin{pmatrix}d_{t+1}\\ y_{t+1}\end{pmatrix} = M\begin{pmatrix}d_t + \varepsilon_t\\ y_t\end{pmatrix},\qquad M = \begin{pmatrix}(1-\tau_d)/\beta & -T/\beta\\ -c(1-\tau_d) & 1 + \sigma\varphi + cT\end{pmatrix},$$

together with $\pi_t = \kappa y_t + \beta\mathbb{E}_t\pi_{t+1}$ and $d_0 = -D\pi_0$. The degree of self-financing of a date-0 shock $\varepsilon_0 \ne 0$ is

$$\nu = \frac{\tau_y\sum_{k\ge0}\beta^k\mathbb{E}_0[y_k] + D\pi_0}{\varepsilon_0 + D\sum_{k\ge0}\beta^{k+1}\mathbb{E}_0[r_k]},$$

which reduces to that of [self-financing rises to one as fiscal adjustment is delayed](degree-of-self-financing-and-fiscal-delay.md) when $\varphi = 0$. Let

$$\bar\varphi = \frac{c\,\tau_y}{\sigma(1-\beta)/\beta + c\beta D} \in \Bigl(0, \frac{\tau_y}{\beta D}\Bigr) .$$

**Claim.** If $\varphi < \bar\varphi$, then for every sufficiently small $\tau_d > 0$:

- $M$ has real eigenvalues $0 \le \lambda_2 < 1 < \lambda_1$;
- along bounded paths, $y_t = \chi(d_t + \varepsilon_t)$ with $\chi = (1 - \tau_d - \beta\lambda_2)/T > 0$;
- expected debt satisfies $\mathbb{E}_t[d_{t+k}] = \lambda_2^{k-1}\mathbb{E}_t[d_{t+1}] \to 0$ as $k \to \infty$;
- the self-financing share is

    $$\nu = \frac{(\tau_y + \kappa D)\chi}{\tau_d + (\tau_y + \kappa D)\chi} \in (0, 1),\qquad \nu \to 1 \text{ as } \tau_d \to 0 .$$

*Proof.*

*Eigenvalues.* The characteristic polynomial is $P(\lambda) = \lambda^2 - S\lambda + \Pi$ with

$$S = \frac{1-\tau_d}{\beta} + 1 + \sigma\varphi + cT,\qquad \Pi = \det M = \frac{(1+\sigma\varphi)(1-\tau_d)}{\beta} \ge 0 .$$

Then $P(1) = \sigma\varphi\bigl(\frac{1-\tau_d}{\beta} - 1\bigr) - cT$. At $\tau_d = 0$ this is $\sigma\varphi(1-\beta)/\beta - c(\tau_y - \beta\varphi D)$, which is negative exactly when $\varphi < \bar\varphi$. By continuity it is
negative for small $\tau_d > 0$. Since $P(0) = \Pi \ge 0$, $P(1) < 0$ and $P \to \infty$, the roots are real with $0 \le \lambda_2 < 1 < \lambda_1$. Moreover,

$$P\Bigl(\frac{1-\tau_d}{\beta}\Bigr) = -\frac{1-\tau_d}{\beta}\,cT < 0,$$

so $\lambda_2 < (1-\tau_d)/\beta < \lambda_1$.

*Saddle path.* For a bounded path, the expected paths $z_k = \mathbb{E}_t[(d_{t+k} + \varepsilon_{t+k}, y_{t+k})]$ satisfy $z_{k+1} = Mz_k$ for $k \ge 0$, because future shocks have mean zero. Boundedness rules
out a component along the eigenvector of $\lambda_1 > 1$, so $z_0$ is an eigenvector of $\lambda_2$. The first row of $(M - \lambda_2)z_0 = 0$ gives $y_t = \chi(d_t + \varepsilon_t)$, with $\chi > 0$
since $\lambda_2 < (1-\tau_d)/\beta$. The debt component then evolves by $\lambda_2$, which gives the decay of expected debt.

*Self-financing.* Let $X = \chi/(1 - \beta\lambda_2)$ and $u = d_0 + \varepsilon_0$.

- *Discounted sums.* $\sum_k\beta^k\mathbb{E}_0[y_k] = Xu$, and $\pi_0 = \kappa Xu$ by the forward solution of the Phillips curve.
- *Initial debt.* $d_0 = -D\pi_0$ gives $u = \varepsilon_0/(1 + \kappa DX)$.
- *Ratio.* Since $r_k = \varphi y_k$, $\nu = (\tau_y + \kappa D)X/\bigl(1 + (\kappa + \beta\varphi)DX\bigr)$.
- *Closed form.* The definition of $\chi$ gives $1 - \beta\lambda_2 = \tau_d + T\chi$. With $T + \beta\varphi D = \tau_y$, the ratio becomes the stated formula.
- *Limit.* As $\tau_d \to 0$, $\lambda_2$ tends to the smaller root at $\tau_d = 0$, which is below $1 < 1/\beta$. So $\chi$ stays bounded away from $0$ and $\nu \to 1$. $\square$

The source states this as part 1 of its Theorem 2. It also proves that for $\varphi > \bar\varphi$ every bounded equilibrium has self-financing bounded by some $\bar\nu(\varphi) < 1$
(part 2); that part is not stated here. A numerical check of $M$ at random parameters agrees with the eigenvalue configuration, the saddle-path slope
and the two forms of $\nu$. It also finds that the saddle configuration fails just above $\bar\varphi$ for small $\tau_d$. The proof is this page's own.

## Depends on

- [New Keynesian economy with finite lives and public debt](new-keynesian-economy-with-finite-lives-and-public-debt.md)
- [Self-financing rises to one as fiscal adjustment is delayed](degree-of-self-financing-and-fiscal-delay.md)

## Proof depends on

None.

## Sources

- G.-M. Angeletos, C. Lian and C. K. Wolf, "Can deficits finance themselves?", *Econometrica* 92(5):1351–1390, 2024, <https://doi.org/10.3982/ECTA21791>, Section 5.1, equation (28) and Theorem 2; Supplemental Material, Appendix B.1, equation (B.1), and Appendix D.5, equations (D.16)–(D.19).
