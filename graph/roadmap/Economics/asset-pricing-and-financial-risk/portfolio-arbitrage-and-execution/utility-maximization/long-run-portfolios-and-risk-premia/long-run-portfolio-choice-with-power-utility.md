# Long-run portfolio choice with power utility

A market has a safe asset with $dS^0_t/S^0_t = r(Y_t)\,dt$ and $n$ risky assets with $dS^i_t/S^i_t = r(Y_t)\,dt + dR^i_t$, where the excess returns $R$ and $k$ state variables $Y$ with values in an open connected $E \subseteq \mathbb R^k$ follow

$$dR_t = \mu(Y_t)\,dt + \sigma(Y_t)\,dZ_t, \qquad dY_t = b(Y_t)\,dt + a(Y_t)\,dW_t, \qquad d\langle Z, W\rangle_t = \rho(Y_t)\,dt,$$

for multivariate Brownian motions $Z$ and $W$. Set $\Sigma = \sigma\sigma'$, $A = aa'$ and $\Upsilon = \sigma\rho a'$.

- *Standing assumptions:* $r \in C^\gamma$, $b, \mu \in C^{1,\gamma}$ and $A, \Sigma, \Upsilon \in C^{2,\gamma}$ on $E$, with $A$ and $\Sigma$ positive definite; and the martingale problem for the generator of $(R, Y)$, with diffusion matrix built from $\Sigma, \Upsilon, A$ and drift $(\mu, b)$, has a unique solution $(P^{(r, y)})$, with $P^y = P^{(0, y)}$.
- A *portfolio* $\pi$ is an $R$-integrable process of proportions of wealth in the risky assets, adapted to the filtration of $(R, Y)$, with wealth $dX^\pi_t/X^\pi_t = r(Y_t)\,dt + \pi_t'\,dR_t$ and $X^\pi_0 = 1$. Preferences are $U(x) = x^p/p$ with $p < 1$, $p \ne 0$, and $q = p/(p - 1)$.
- For an adapted process $\eta$ of *risk premia*, the *stochastic discount factor* is

    $$M^\eta_t = \exp\Big(-\int_0^t r(Y_s)\,ds\Big)\,\mathcal E\Big(-\int_0^\cdot (\mu'\Sigma^{-1} + \eta'\Upsilon'\Sigma^{-1})\sigma\,dZ + \int_0^\cdot \eta'a\,dW\Big)_t,$$

    and $X^\pi M^\eta$ is a supermartingale for every $\pi$ and $\eta$.

- With $u_T(y)$ the maximal value of $\frac1p E^y_P[(X^\pi_T)^p]$ over portfolios, a pair $(\pi, \eta)$ of continuous functions on $E$, used as $\pi(Y_t)$ and $\eta(Y_t)$, is *long-run optimal* if for every $y \in E$

    $$\limsup_{T \to \infty}\frac1p\Big(\frac1T\log E^y_P[(M^\eta_T)^q]^{1-p} - \frac1T\log E^y_P[(X^\pi_T)^p]\Big) = 0.$$

## Sources

- P. Guasoni and S. Robertson, "Portfolios and risk premia for the long run", *The Annals of Applied Probability* 22(1):239–284, 2012, <https://doi.org/10.1214/11-AAP767>, read from the IMS electronic reprint arXiv:1203.1399v1, which differs from the original only in pagination and typographic detail: Section 1, (1)–(13), Assumptions 1 and 2, and Definitions 4 and 6.
