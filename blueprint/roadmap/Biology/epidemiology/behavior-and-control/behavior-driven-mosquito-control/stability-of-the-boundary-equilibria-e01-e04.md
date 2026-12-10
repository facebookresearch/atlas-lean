# Stability of the boundary equilibria E01–E04

This page answers when each boundary equilibrium of the household breeding-site control game, with no control or full control, is locally asymptotically stable. The answer is given in terms of the basic offspring number of the mosquitoes and the ratio of perceived risks.

**Model.** Aquatic mosquitoes $L_v$, adult mosquitoes $A_v$ and the fraction $w \in [0,1]$ of households removing breeding sites evolve by

$$\begin{aligned}
\dot L_v &= rbA_v\Big(1 - \frac{L_v}{K_v(w)}\Big) - (\nu_L + \mu_L)L_v, \qquad K_v(w) = K_{v_{\max}} - w\,(K_{v_{\max}} - K_{v_{\min}}),\\
\dot A_v &= \nu_L L_v - \mu_A A_v,\\
\dot w &= k\,w(1-w)\big(-r_c + r_d\,m\,A_v\big),
\end{aligned}$$

where control lowers the aquatic carrying capacity from $K_{v_{\max}}$ to $K_{v_{\min}}$, $r_c > 0$ is the perceived cost of control and $r_d m A_v$ the perceived risk of not controlling, which grows with mosquito abundance (imitation dynamics with rate $k$). Here $r$ is the proportion of females among mosquitoes, $b$ the number of eggs a female lays per unit of time, $\nu_L$ the rate at which aquatic mosquitoes become adults, $\mu_L$ and $\mu_A$ the death rates of aquatic and adult mosquitoes, $r_d > 0$ the perceived risk of mosquito-borne infection and $m$ the sensitivity of household behavior to mosquito abundance. Points are written $(L_v, A_v, w)$. Let

$$N = \frac{\nu_L\, r b}{(\nu_L + \mu_L)\mu_A}, \qquad \alpha = \frac{m\nu_L}{\mu_A},$$

so $N$ is the basic offspring number, the average number of adult mosquitoes one adult produces in its lifetime. The boundary equilibria are $E_{01} = (0,0,0)$, $E_{02} = (0,0,1)$ and, for $N > 1$,

$$E_{03} = \Big(K_{v_{\max}}\big(1 - \tfrac1N\big),\ \tfrac{\nu_L}{\mu_A}K_{v_{\max}}\big(1 - \tfrac1N\big),\ 0\Big), \qquad E_{04} = \Big(K_{v_{\min}}\big(1 - \tfrac1N\big),\ \tfrac{\nu_L}{\mu_A}K_{v_{\min}}\big(1 - \tfrac1N\big),\ 1\Big).$$

**Theorem.** $E_{01}$ is locally asymptotically stable if $N < 1$ and unstable if $N > 1$, $E_{02}$ is always unstable, $E_{03}$ is locally asymptotically stable if $r_c/r_d > \alpha K_{v_{\max}}(1 - 1/N)$ and unstable if $r_c/r_d < \alpha K_{v_{\max}}(1 - 1/N)$, and $E_{04}$ is locally asymptotically stable if $r_c/r_d < \alpha K_{v_{\min}}(1 - 1/N)$ and unstable if $r_c/r_d > \alpha K_{v_{\min}}(1 - 1/N)$.

## Depends on

- [Boundary equilibria of the breeding-site game](boundary-equilibria-of-the-breeding-site-game.md)

## Proof depends on

None.

## Expansion

With $w$ frozen, the mosquito subsystem is a stage-structured logistic model with threshold $N$ and equilibrium $L_v^* = K_v(w)(1 - 1/N)$.

## Sources

- M. R. Rahman, C. Kottegoda and L. M. Stolerman, "Oscillatory Regimes in a Game-Theoretic Model for Mosquito Population Dynamics under Breeding Site Control", *Mathematical Biosciences* 402 (2026), 109831, Theorem 2, <https://doi.org/10.1016/j.mbs.2026.109831> (preprint arXiv:2601.05222).
