# Stability of the complete-infection equilibrium

This page concerns a two-sex mosquito model in which Wolbachia passes from mated infected females to their offspring. It asks when a state in which every mosquito carries Wolbachia resists the introduction of a small number of uninfected mosquitoes.

**Model.** Aquatic-stage mosquitoes $A_u, A_w$ (uninfected, Wolbachia-infected), unmated females $F_u, F_w$, mated females $F_{pu}$ (uninfected, fertile), $F_{pw}$ (infected) and $F_{ps}$ (uninfected female mated with an infected male, sterile by cytoplasmic incompatibility), and males $M_u, M_w$ evolve by

$$ \dot A_u = \eta_u F_{pu} + v_u \eta_w F_{pw} - (\mu_a + \psi) A_u, \qquad \dot A_w = v_w \eta_w F_{pw} - (\mu_a + \psi) A_w, $$

$$ \dot F_u = b_f \psi A_u - (\sigma + \mu_{fu}) F_u, \quad \dot F_w = b_f \psi A_w - (\sigma + \mu_{fw}) F_w, \quad \dot F_{pu} = \sigma m_u F_u - \mu_{fu} F_{pu}, \quad \dot F_{pw} = \sigma F_w - \mu_{fw} F_{pw}, $$

$$ \dot M_u = b_m \psi A_u - \mu_{mu} M_u, \qquad \dot M_w = b_m \psi A_w - \mu_{mw} M_w, \qquad \dot F_{ps} = \sigma m_w F_u - \mu_{fw} F_{ps}, $$

where $m_u = M_u/(M_u + M_w)$, $m_w = 1 - m_u$, the oviposition rates are $\eta_{u,w} = \phi_{u,w}(1 - (A_u + A_w)/K_a)$, $v_w \in [0,1]$ is the maternal transmission efficiency, $v_u = 1 - v_w$, $\psi$ is the development rate and $b_f + b_m = 1$. Here $b_f$ and $b_m$ are the fractions of emerging adults that are female and male, $\phi_u$ and $\phi_w$ are the egg-laying rates of uninfected and infected mated females when breeding sites are abundant, $K_a$ is the carrying capacity of the aquatic stage, $\sigma$ is the mating rate, and $\mu_a$, $\mu_{fu}$, $\mu_{fw}$, $\mu_{mu}$, $\mu_{mw}$ are the constant per capita death rates of aquatic-stage mosquitoes, uninfected females, infected females, uninfected males and infected males. The equation for $F_{ps}$ is decoupled from the others.

**Threshold quantity.** The next-generation number of infected eggs per infected egg is

$$ \mathbb{G}_{0w} = v_w b_f \frac{\psi}{\mu_a + \psi} \frac{\sigma}{\sigma + \mu_{fw}} \frac{\phi_w}{\mu_{fw}}. $$

**Complete-infection equilibrium.** This is the equilibrium with no uninfected mosquitoes, $A_u = F_u = F_{pu} = M_u = 0$. It requires the term $v_u \eta_w F_{pw}$ in $\dot A_u$ to vanish, so it can exist only for $v_w = 1$. Its infected components are

$$ A_w^c = K_a\Bigl(1 - \frac{1}{\mathbb{G}_{0w}}\Bigr), \qquad F_w^c = b_f \frac{\psi}{\mu_{fw} + \sigma} A_w^c, \qquad F_{pw}^c = b_f \frac{\psi \sigma}{(\mu_{fw} + \sigma) \mu_{fw}} A_w^c, \qquad M_w^c = b_m \frac{\psi}{\mu_{mw}} A_w^c. $$

**Theorem.** The complete-infection equilibrium (possible only for $v_w = 1$) is locally asymptotically stable if $\mathbb{G}_{0w} > 1$.

## Expansion

Stability follows from the Jacobian at the equilibrium: at the complete-infection state the uninfected subsystem is suppressed because every uninfected female mates with an infected male and becomes sterile.

## Sources

- Zhuolin Qu, Ling Xue, James M. Hyman, "Modeling the Transmission of Wolbachia in Mosquitoes for Controlling Mosquito-Borne Diseases", SIAM Journal on Applied Mathematics 78 (2018), 826–852, <https://doi.org/10.1137/17m1130800>. Published version of arXiv:1708.03025, cited next; locators there refer to the arXiv version.
- Zhuolin Qu, Ling Xue, James M. Hyman, "Modeling the transmission of Wolbachia in mosquitoes for controlling mosquito-borne diseases", arXiv (2017). Section 4 (stability of the complete-infection equilibrium). <https://doi.org/10.48550/arXiv.1708.03025>
