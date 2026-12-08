
# Job-matching economy with learning about match quality

A unit mass of workers and a large mass of firms are risk neutral and discount at rate $r > 0$. A firm–worker match has quality $\mu \in \{\mu_L, \mu_H\}$ with $\mu_L < \mu_H$, unknown to both. A new match is good, $\mu = \mu_H$, with prior probability $p_0 \in (0, 1)$. Cumulative output is $X_t = \mu t + \sigma Z_t$ for a standard Brownian motion $Z$ and $\sigma > 0$. Both parties update the posterior $p_t$ that the match is good. Writing $s = (\mu_H - \mu_L)/\sigma$ for the signal-to-noise ratio, the posterior is a martingale diffusion

$$dp_t = s\, p_t (1 - p_t)\, d\bar Z_t, \qquad \Sigma(p) = \tfrac12 s^2 p^2 (1 - p)^2,$$

where $\bar Z$ is the innovation process and $\Sigma$ is half the instantaneous variance of beliefs. Expected output at belief $p$ is $\bar\mu(p) = p\mu_H + (1 - p)\mu_L$.

Matches are destroyed at Poisson rate $\delta > 0$. An unemployed worker has flow income $b \in [\mu_L, \bar\mu(p_0)]$ and meets an open vacancy at rate $\lambda > 0$. Vacancies cost a flow $\kappa > 0$ and enter freely. With $a$ searching workers and $v$ vacancies, meetings occur at rate $m(a, v) = a^\eta v^{1 - \eta}$ for some $\eta \in (0, 1)$, so $\lambda = \theta^{1 - \eta}$ with tightness $\theta = v/a$, and a vacancy is filled at rate $\theta^{-\eta}$. Wages are set by generalized Nash bargaining with worker weight $\beta \in (0, 1)$, renegotiated continuously.

With $U$ the value of unemployment, $W(p)$ the value of a worker in a match with belief $p$, $J(p)$ the firm's value of that match, and $w(p)$ the wage, the values satisfy, on the region where the match continues,

$$rU = b + \lambda\, [W(p_0) - U],$$

$$rW(p) = w(p) + \Sigma(p)\, W''(p) - \delta\, [W(p) - U],$$

$$rJ(p) = \bar\mu(p) - w(p) + \Sigma(p)\, J''(p) - \delta J(p).$$

*Nash sharing* is the rule $\beta J(p) = (1 - \beta)\, [W(p) - U]$. A match separates when the belief falls to a threshold $\underline p$ at which $J(\underline p) = 0$ and $J'(\underline p+) = 0$ (value matching and smooth pasting).

## Expansion

Statement prerequisites:

None: the definition is stated directly in terms of real functions and a diffusion; it uses no other page of the graph.

Proof prerequisites:

None: this page is a definition and states no result to prove.

## Sources
- G. Moscarini, "Job matching and the wage distribution", *Econometrica* 73(2):481–516, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00586.x> (version read: the typeset journal article): Section 2 (the economy), Section 3.1 (the filtering equation (3.1), which the source takes from the theory of filtering for diffusions), Section 3.2 (the equations (3.2) and (3.3), the bargaining rule (3.4) and the sharing rule (3.5)), and Section 7 (the matching function (7.2) and free entry (7.3)). On-the-job search (Section 6) is not part of this definition.
