# Forward invariance in a two-sex Wolbachia model

This page concerns a nine-compartment ODE model of Wolbachia spreading in a mosquito population with aquatic stages, unmated and mated females, and males. It asks whether solutions exist, are unique, and stay in a bounded region of nonnegative population sizes for all later times.

**Model.** Aquatic-stage mosquitoes $A_u, A_w$ (uninfected, Wolbachia-infected), unmated females $F_u, F_w$, mated females $F_{pu}$ (uninfected, fertile), $F_{pw}$ (infected) and $F_{ps}$ (uninfected female mated with an infected male, sterile by cytoplasmic incompatibility), and males $M_u, M_w$ evolve by

$$ \dot A_u = \eta_u F_{pu} + v_u \eta_w F_{pw} - (\mu_a + \psi) A_u, \qquad \dot A_w = v_w \eta_w F_{pw} - (\mu_a + \psi) A_w, $$

$$ \dot F_u = b_f \psi A_u - (\sigma + \mu_{fu}) F_u, \quad \dot F_w = b_f \psi A_w - (\sigma + \mu_{fw}) F_w, \quad \dot F_{pu} = \sigma m_u F_u - \mu_{fu} F_{pu}, \quad \dot F_{pw} = \sigma F_w - \mu_{fw} F_{pw}, $$

$$ \dot M_u = b_m \psi A_u - \mu_{mu} M_u, \qquad \dot M_w = b_m \psi A_w - \mu_{mw} M_w, \qquad \dot F_{ps} = \sigma m_w F_u - \mu_{fw} F_{ps}, $$

where $m_u = M_u/(M_u + M_w)$, $m_w = 1 - m_u$, the oviposition rates are $\eta_{u,w} = \phi_{u,w}(1 - (A_u + A_w)/K_a)$, $v_w \in [0,1]$ is the maternal transmission efficiency, $v_u = 1 - v_w$, $\psi$ is the development rate and $b_f + b_m = 1$. Here $b_f$ and $b_m$ are the fractions of emerging adults that are female and male, $\phi_u$ and $\phi_w$ are the egg-laying rates of uninfected and infected mated females when breeding sites are abundant, $K_a$ is the carrying capacity of the aquatic stage, $\sigma$ is the mating rate, and $\mu_a$, $\mu_{fu}$, $\mu_{fw}$, $\mu_{mu}$, $\mu_{mw}$ are the constant per capita death rates of aquatic-stage mosquitoes, uninfected females, infected females, uninfected males and infected males. All these rates and $K_a$ are positive constants. The mating fractions $m_u$ and $m_w$ are the probabilities that a mating female meets an uninfected or an infected male, so they are defined only when the total male population $M_u + M_w$ is positive.

**Domain.** Let

$$ \mathcal{D} = \Big\{ A_u, A_w, F_u, F_w, F_{pu}, F_{pw}, F_{ps}, M_u, M_w \ge 0 :\ A_u + A_w \le K_a,\ F_u + F_w \le \frac{b_f \psi K_a}{\sigma + \mu_{fu}},\ F_{pu} + F_{pw} + F_{ps} \le \frac{\sigma}{\sigma + \mu_{fu}} \frac{b_f \psi K_a}{\mu_{fu}},\ M_u + M_w \le \frac{b_m \psi K_a}{\mu_{mu}} \Big\}. $$

**Theorem.** If Wolbachia does not lower the death rates, $\mu_{fw} \ge \mu_{fu}$ and $\mu_{mw} \ge \mu_{mu}$, and the initial total male population $M_u + M_w$ is positive, then for initial data in $\mathcal{D}$ the system has a unique solution, and it remains in $\mathcal{D}$ for all $t > 0$.

**Remark.** The source states this theorem without the death-rate inequalities, but its proof uses them, and they are needed. At the point of $\mathcal{D}$ with $A_u = 0$, $A_w = K_a$, $F_u = 0$, $F_w = b_f\psi K_a/(\sigma + \mu_{fu})$, one gets $(F_u + F_w)' = b_f\psi K_a(\mu_{fu} - \mu_{fw})/(\sigma + \mu_{fu}) > 0$ when $\mu_{fw} < \mu_{fu}$, so the solution leaves $\mathcal{D}$. The source also gives no meaning to $m_u$ when $M_u = M_w = 0$, so this page requires positive initial males. This condition is kept for all later times, because $(M_u + M_w)' \ge -\mu_{mw}(M_u + M_w)$ when $A_u, A_w \ge 0$ and $\mu_{mw} \ge \mu_{mu}$, so $M_u + M_w$ decays at most exponentially and stays positive.

## Sources

- Zhuolin Qu, Ling Xue, James M. Hyman, "Modeling the Transmission of Wolbachia in Mosquitoes for Controlling Mosquito-Borne Diseases", SIAM Journal on Applied Mathematics 78 (2018), 826–852, <https://doi.org/10.1137/17m1130800>. Published version of arXiv:1708.03025, cited next; locators there refer to the arXiv version.
- Zhuolin Qu, Ling Xue, James M. Hyman, "Modeling the transmission of Wolbachia in mosquitoes for controlling mosquito-borne diseases", arXiv (2017). Section 2, Theorem 2.1 (Forward Invariance). <https://doi.org/10.48550/arXiv.1708.03025>
