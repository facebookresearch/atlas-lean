# THANK aggregate-demand block

A mass $1 - \lambda$ of savers ($S$) and $\lambda$ of hand-to-mouth households ($H$) switch types: a saver stays a saver with
probability $s$, an $H$ household stays $H$ with probability $h$ ($0 \le s, h \le 1$, not both $1$), and
$\lambda = (1-s)/(2-s-h)$ is the stationary share of $H$. Savers self-insure
with bonds, $H$ households are constrained, and liquidity is in zero net supply. Firms' profits are taxed at rate $\tau^D$
and rebated to $H$; $\varphi$ is the inverse Frisch elasticity and $\sigma$ the intertemporal elasticity. In the source's
log-linear approximation around the stationary distribution, with $0 < \lambda < 1$, individual consumption relates to
aggregate income $y_t = c_t$ by

$$c^H_t = \chi y_t,\qquad c^S_t = \frac{1 - \lambda\chi}{1 - \lambda}y_t,\qquad \chi = 1 + \varphi\Bigl(1 - \frac{\tau^D}{\lambda}\Bigr),$$

so income inequality $\gamma_t = y^S_t - y^H_t = (1 - \chi)y_t/(1 - \lambda)$ is procyclical if $\chi < 1$ and countercyclical if
$\chi > 1$. Substituting into the saver's self-insurance Euler equation
$c^S_t = s\mathbb{E}_tc^S_{t+1} + (1 - s)\mathbb{E}_tc^H_{t+1} - \sigma(i_t - \mathbb{E}_t\pi_{t+1})$ gives the aggregate Euler–IS equation

$$c_t = \delta\mathbb{E}_tc_{t+1} - \sigma\frac{1-\lambda}{1-\lambda\chi}(i_t - \mathbb{E}_t\pi_{t+1}),\qquad \delta = 1 + (\chi - 1)\frac{1-s}{1-\lambda\chi},$$

with $\lambda\chi < 1$ maintained. The simplest supply side is the static Phillips curve $\pi_t = \kappa c_t$.

## Depends on

None.

## Proof depends on

None.

## Sources

- F. O. Bilbiie, "Monetary policy and heterogeneity: an analytical framework", *Review of Economic Studies* 92(4):2398–2436, 2025, <https://doi.org/10.1093/restud/rdae066>, Section 2: equations (1)–(13) and (8).
