# Existence of the interior equilibrium E05

This page asks when the household breeding-site control game has an equilibrium with partial household engagement. At such an equilibrium mosquitoes persist and only a fraction of households remove breeding sites.

**Model.** Aquatic mosquitoes $L_v$, adult mosquitoes $A_v$ and the fraction $w \in [0,1]$ of households removing breeding sites evolve by

$$\begin{aligned}
\dot L_v &= rbA_v\Big(1 - \frac{L_v}{K_v(w)}\Big) - (\nu_L + \mu_L)L_v, \qquad K_v(w) = K_{v_{\max}} - w\,(K_{v_{\max}} - K_{v_{\min}}),\\
\dot A_v &= \nu_L L_v - \mu_A A_v,\\
\dot w &= k\,w(1-w)\big(-r_c + r_d\,m\,A_v\big),
\end{aligned}$$

where control lowers the aquatic carrying capacity from $K_{v_{\max}}$ to $K_{v_{\min}}$, $r_c > 0$ is the perceived cost of control and $r_d m A_v$ the perceived risk of not controlling, which grows with mosquito abundance (imitation dynamics with rate $k$). Here $r$ is the proportion of females among mosquitoes, $b$ the number of eggs a female lays per unit of time, $\nu_L$ the rate at which aquatic mosquitoes become adults, $\mu_L$ and $\mu_A$ the death rates of aquatic and adult mosquitoes, $r_d > 0$ the perceived risk of mosquito-borne infection and $m$ the sensitivity of household behavior to mosquito abundance. Points are written $(L_v, A_v, w)$. Let

$$N = \frac{\nu_L\, r b}{(\nu_L + \mu_L)\mu_A}, \qquad \alpha = \frac{m\nu_L}{\mu_A},$$

so $N$ is the basic offspring number, the average number of adult mosquitoes one adult produces in its lifetime.

**Proposition.** *(Partial engagement.)* The steady state
$$E_{05} = \left(\frac{\mu_A r_c}{r_d m \nu_L},\ \frac{r_c}{r_d m},\ \frac{K_{v_{\max}} - \frac{\mu_A r_c}{r_d m\nu_L(1 - 1/N)}}{K_{v_{\max}} - K_{v_{\min}}}\right),$$
with third coordinate $w^* \in [0,1]$, exists iff $N > 1$ and $\alpha K_{v_{\min}}(1 - 1/N) \le r_c/r_d \le \alpha K_{v_{\max}}(1 - 1/N)$. It is an interior equilibrium, with $0 < w^* < 1$, iff $N > 1$ and both inequalities are strict: at the lower bound $w^* = 1$, and at the upper bound $w^* = 0$.

## Depends on

None.

## Proof depends on

None.

## Expansion

With $w$ frozen, the mosquito subsystem is a stage-structured logistic model with threshold $N$ and equilibrium $L_v^* = K_v(w)(1 - 1/N)$. The behavioral equation is a replicator equation whose payoff difference changes sign at $A_v = r_c/(r_d m)$; matching this level with the mosquito equilibrium determines $w^*$, which must lie in $[0,1]$. Writing $x = r_c/r_d$, one has $w^* = \big(K_{v_{\max}} - x/(\alpha(1 - 1/N))\big)/(K_{v_{\max}} - K_{v_{\min}})$, which decreases in $x$ from $1$ at $x = \alpha K_{v_{\min}}(1 - 1/N)$ to $0$ at $x = \alpha K_{v_{\max}}(1 - 1/N)$.

## Sources

- M. R. Rahman, C. Kottegoda and L. M. Stolerman, "Oscillatory Regimes in a Game-Theoretic Model for Mosquito Population Dynamics under Breeding Site Control", *Mathematical Biosciences* 402 (2026), 109831, Proposition 2, <https://doi.org/10.1016/j.mbs.2026.109831> (preprint arXiv:2601.05222).
