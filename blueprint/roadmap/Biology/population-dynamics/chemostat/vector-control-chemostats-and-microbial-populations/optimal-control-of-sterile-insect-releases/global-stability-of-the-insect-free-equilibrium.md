# Global stability of the insect-free equilibrium

This page concerns the long-time behaviour of the reduced model of wild males and fertilized wild females under a constant release of sterile males at a rate above the critical release rate: whether the wild population vanishes from every initial state, and how fast.

**Model.** Let $M$ and $F$ be wild males and fertilized wild females, and $M_S$ released sterile males, released at rate $u(t) \ge 0$:

$$
\begin{aligned}
\dot M &= r\rho\,\frac{F M}{M + \gamma M_S}\,e^{-\beta(M + F)} - \mu_M M,\\
\dot F &= (1 - r)\rho\,\frac{F M}{M + \gamma M_S}\,e^{-\beta(M + F)} - \mu_F F,\\
\dot M_S &= u(t) - \mu_S M_S ,
\end{aligned}
$$

with sex ratio $r \in (0,1)$, fecundity $\rho$, mating competitiveness $\gamma > 0$ of sterile males (a female mates with a wild male with probability $M/(M + \gamma M_S)$), density-dependent larval survival $e^{-\beta(M+F)}$ and mortalities $\mu_M, \mu_F, \mu_S$. The **basic offspring numbers** are

$$
\mathcal{N}_F = \frac{(1 - r)\rho}{\mu_F}, \qquad \mathcal{N}_M = \frac{r\rho}{\mu_M},
$$

and the wild population is naturally persistent when they exceed $1$.

For constant release $u \equiv \Lambda$, $M_S \to \Lambda/\mu_S$, and the reduced $(M, F)$ system with $M_S = \Lambda/\mu_S$ is considered:

$$
\begin{aligned}
\dot M &= r\rho\,\frac{F M}{M + \gamma \Lambda/\mu_S}\,e^{-\beta(M + F)} - \mu_M M,\\
\dot F &= (1 - r)\rho\,\frac{F M}{M + \gamma \Lambda/\mu_S}\,e^{-\beta(M + F)} - \mu_F F.
\end{aligned}
$$

**Critical release rate.** Assume $\mathcal{N}_F > 1$, and let $\phi^{\mathrm{crit}} > 0$ be the unique positive solution of

$$
1 + \phi\Big(1 + \sqrt{1 + \tfrac{2}{\phi}}\Big) = \mathcal{N}_F \exp\Big[-\frac{2}{1 + \sqrt{1 + 2/\phi}}\Big], \qquad \Lambda^{\mathrm{crit}} = \frac{2\mu_S}{\beta\gamma}\,\frac{\phi^{\mathrm{crit}}}{1 + \mathcal{N}_F/\mathcal{N}_M} .
$$

**Theorem.** Assume $\mathcal{N}_F > 1$ and $\Lambda > \Lambda^{\mathrm{crit}}$. Then for the reduced system the insect-free equilibrium $(0,0)$ is globally exponentially stable.

## Expansion

Above the critical release rate no positive equilibrium remains and a Lyapunov or comparison argument gives global exponential convergence to elimination.

## Sources

- Pierre-Alexandre Bliman, Daiver Cardona-Salgado, Yves Dumont and Olga Vasilieva, "Optimal Control Approach for Implementation of Sterile Insect Techniques", arXiv (2019), Section 2, Theorem 2 (recalled from Bliman et al. 2019), <https://doi.org/10.48550/arXiv.1911.00034>.
- P.-A. Bliman, D. Cardona-Salgado, Y. Dumont and O. Vasilieva, "Implementation of control strategies for sterile insect techniques", Mathematical Biosciences 314 (2019), 43–60, <https://doi.org/10.1016/j.mbs.2019.06.002>.
