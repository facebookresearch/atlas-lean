# Island economy with Ss price setting

**Households** (equations (1)–(5)). There is a continuum of islands $z$ of mass one, each with a continuum of households of mass one, who supply labor
only on their own island; consumption is perfectly insured across islands, and profits are redistributed lump sum. A household on island $z$ maximizes

$$E_t\sum_{i\ge0}\beta^i\Bigl\{\log\Bigl[C_{t+i}\Bigl(\frac{M_{t+i}}{P_{t+i}}\Bigr)^\nu\Bigr] - \frac{1}{1+\varphi}N_{z,t+i}^{1+\varphi}\Bigr\}$$

subject to its budget constraint, with nominal wage $W_{z,t}$, price index $P_t$, money $M_t$, one-period nominal bonds in zero net supply and the
nominal interest rate $R^n_t$. Its first-order conditions are

$$\frac{W_{z,t}}{P_t} = \frac{N_{z,t}^\varphi}{1/C_t},\qquad E_t\Bigl\{\beta\frac{C_t}{C_{t+1}}R^n_t\frac{P_t}{P_{t+1}}\Bigr\} = 1,\qquad \frac{M_t}{P_t} = \nu C_t\frac{R^n_t}{R^n_t - 1} .$$

**Final goods** (equations (6)–(8)). Competitive final-goods firms combine intermediate goods $Y^j_{z,t}$ with elasticity $\varepsilon > 1$:

$$Y_t = \Bigl[\int_0^1\!\!\int_0^1(Y^j_{z,t})^{\frac{\varepsilon-1}{\varepsilon}}dj\,dz\Bigr]^{\frac{\varepsilon}{\varepsilon-1}},\qquad Y^j_{z,t} = \Bigl(\frac{Q^j_{z,t}}{P_t}\Bigr)^{-\varepsilon}Y_t,\qquad P_t = \Bigl[\int_0^1\!\!\int_0^1(Q^j_{z,t})^{1-\varepsilon}dj\,dz\Bigr]^{\frac{1}{1-\varepsilon}},$$

where $Q^j_{z,t}$ is the nominal price of intermediate good $j$ on island $z$.

**Intermediate goods firms** (equations (9)–(10)).

- *Technology.* Firm $j$ on island $z$ produces $Y^j_{z,t} = X^j_{z,t}N^j_{z,t}$.
- *Turbulence.* Each period, with probability $1 - \alpha$, independently across islands, island $z$ is hit by turbulence. A random fraction $1 - \tau$ of its
    firms are then replaced by entrants with $X = 1$, which set their price optimally on entry, and each surviving firm draws

    $$X^j_{z,t} = X^j_{z,t-1}e^{\xi^j_{z,t}},$$

    with $\xi^j_{z,t}$ i.i.d. across firms, uniform with mean zero and density $1/\phi$; without turbulence $X^j_{z,t} = X^j_{z,t-1}$.

- *Costs.* Changing the nominal price costs $b(X^j_{z,t})^{\varepsilon-1}$ units of the final good. To learn its shock and decide whether to adjust, a firm must
    first pay a decision cost $d(X^j_{z,t})^{\varepsilon-1}$. The source assumes that $d$ lies in the range in which firms pay it exactly in periods of
    turbulence; it derives bounds on that range in its Appendix C.

**Money and the approximation** (equations (11)–(12)). The money stock follows an exogenous first-order Markov process with
$|\ln M_{t+k} - \ln M_t| \le m$ for $k < k(m)$, where $k(m)$ is the least integer with $\alpha^{k(m)} \le cm$ for a fixed $c > 0$. The source approximates
around the zero-inflation steady state without shocks or frictions, treating $\varsigma = (m, \phi, \sqrt b, \sqrt d)$ as first order, so that $b$ and $d$ are second
order; $\mathcal{O}^3(\lVert\varsigma\rVert)$ denotes terms of third order. It assumes

$$\phi > 4q + 2m,$$

where $q$ is the distance in logs between either price-adjustment trigger and the target.

**The firm's problem** (equations (13)–(19)). With the markup $\mu_t = Q_tX_t/W_t$, real profits net of the menu cost are $X_t^{\varepsilon-1}\Pi_t$, where

$$\Pi_t = A_t\mu_t^{-\varepsilon}(\mu_t - 1) - b_t,\qquad A_t = P_t^{\varepsilon-1}W_t^{1-\varepsilon}Y_t,$$

and $b_t = b$ if the price changes at $t$ and $0$ otherwise. Let $\Lambda_{t,t+i} = U'(C_{t+i})/U'(C_t)$, let $\tilde\mu_t = \mu_{t-1}(X_t/X_{t-1})(W_{t-1}/W_t)$ be the inherited
markup, and let $\Omega_t$ summarize the aggregate state. The normalized value $v(\tilde\mu_t, \Omega_t)$ of a firm that has paid the decision cost, and the value
$\bar v(\mu_t, \Omega_t)$ after its price decision, satisfy

$$v(\tilde\mu_t, \Omega_t) = \max\bigl\{\bar v(\tilde\mu_t, \Omega_t),\ \max_{\mu_t}\bar v(\mu_t, \Omega_t) - b\bigr\},$$

$$\bar v(\mu_t, \Omega_t) = A_t\mu_t^{-\varepsilon}(\mu_t - 1) + \alpha\beta E_t\Lambda_{t,t+1}\bar v\Bigl(\mu_t\frac{W_t}{W_{t+1}}, \Omega_{t+1}\Bigr) + (1 - \alpha)\tau\beta E_t\Lambda_{t,t+1}e^{(\varepsilon-1)\xi_{t+1}}v\Bigl(\mu_t\frac{W_t}{W_{t+1}}e^{\xi_{t+1}}, \Omega_{t+1}\Bigr) .$$

An *Ss policy* is given by a target markup $\mu^*_t$ and triggers $\mu^L_t \le \mu^*_t \le \mu^H_t$: in a period of turbulence, the firm adjusts to $\ln\mu^*_t$ if
$\ln\mu_t \notin [\ln\mu^L_t, \ln\mu^H_t]$. The corresponding nominal prices are $Q^*_t$, $Q^L_t$ and $Q^H_t$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Gertler and J. Leahy, "A Phillips curve with an Ss foundation", *Journal of Political Economy* 116(3):533–572, 2008, <https://doi.org/10.1086/589522>, Section II, equations (1)–(11); Section III, equation (12) and footnote 8; Section IV.A, equations (13)–(19) (pp.537–546).
