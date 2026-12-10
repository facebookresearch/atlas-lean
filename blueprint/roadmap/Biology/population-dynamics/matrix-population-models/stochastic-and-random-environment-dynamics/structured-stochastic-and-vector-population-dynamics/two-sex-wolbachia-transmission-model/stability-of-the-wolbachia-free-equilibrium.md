# Stability of the Wolbachia-free equilibrium

This page concerns a two-sex mosquito model in which Wolbachia passes from mated infected females to their offspring. It asks when a mosquito population with no infected mosquitoes resists the introduction of a small number of Wolbachia-infected mosquitoes.

**Model.** Aquatic-stage mosquitoes $A_u, A_w$ (uninfected, Wolbachia-infected), unmated females $F_u, F_w$, mated females $F_{pu}$ (uninfected, fertile), $F_{pw}$ (infected) and $F_{ps}$ (uninfected female mated with an infected male, sterile by cytoplasmic incompatibility), and males $M_u, M_w$ evolve by

$$ \dot A_u = \eta_u F_{pu} + v_u \eta_w F_{pw} - (\mu_a + \psi) A_u, \qquad \dot A_w = v_w \eta_w F_{pw} - (\mu_a + \psi) A_w, $$

$$ \dot F_u = b_f \psi A_u - (\sigma + \mu_{fu}) F_u, \quad \dot F_w = b_f \psi A_w - (\sigma + \mu_{fw}) F_w, \quad \dot F_{pu} = \sigma m_u F_u - \mu_{fu} F_{pu}, \quad \dot F_{pw} = \sigma F_w - \mu_{fw} F_{pw}, $$

$$ \dot M_u = b_m \psi A_u - \mu_{mu} M_u, \qquad \dot M_w = b_m \psi A_w - \mu_{mw} M_w, \qquad \dot F_{ps} = \sigma m_w F_u - \mu_{fw} F_{ps}, $$

where $m_u = M_u/(M_u + M_w)$, $m_w = 1 - m_u$, the oviposition rates are $\eta_{u,w} = \phi_{u,w}(1 - (A_u + A_w)/K_a)$, $v_w \in [0,1]$ is the maternal transmission efficiency, $v_u = 1 - v_w$, $\psi$ is the development rate and $b_f + b_m = 1$. Here $b_f$ and $b_m$ are the fractions of emerging adults that are female and male, $\phi_u$ and $\phi_w$ are the egg-laying rates of uninfected and infected mated females when breeding sites are abundant, $K_a$ is the carrying capacity of the aquatic stage, $\sigma$ is the mating rate, and $\mu_a$, $\mu_{fu}$, $\mu_{fw}$, $\mu_{mu}$, $\mu_{mw}$ are the constant per capita death rates of aquatic-stage mosquitoes, uninfected females, infected females, uninfected males and infected males. The equation for $F_{ps}$ is decoupled from the others.

**Threshold quantities.** The next-generation number $\mathbb{G}_{0u}$ is the number of uninfected eggs that one uninfected egg produces in one mosquito life cycle. The next-generation number $\mathbb{G}_{0w}$ is the number of infected eggs that one infected egg produces in one life cycle. They are

$$ \mathbb{G}_{0u} = b_f \frac{\psi}{\mu_a + \psi} \frac{\sigma}{\sigma + \mu_{fu}} \frac{\phi_u}{\mu_{fu}}, \qquad \mathbb{G}_{0w} = v_w b_f \frac{\psi}{\mu_a + \psi} \frac{\sigma}{\sigma + \mu_{fw}} \frac{\phi_w}{\mu_{fw}}. $$

The basic reproduction number of Wolbachia, $\mathcal{R}_0$, is the ratio of these two numbers. It is the factor by which the ratio of new infected eggs to new uninfected eggs changes from one generation to the next, and it is defined by

$$ \mathcal{R}_0 = \frac{\mathbb{G}_{0w}}{\mathbb{G}_{0u}} = v_w \frac{\mu_{fu} \phi_w (\sigma + \mu_{fu})}{\mu_{fw} \phi_u (\sigma + \mu_{fw})}. $$

**Wolbachia-free equilibrium.** This is the equilibrium with no infected mosquitoes, $A_w = F_w = F_{pw} = M_w = F_{ps} = 0$. With $\mathbb{G}_{0u} > 1$ the Wolbachia-free equilibrium has $A_u^0 = K_a(1 - 1/\mathbb{G}_{0u})$, and its other uninfected components follow from setting the derivatives to zero: $F_u^0 = b_f \psi A_u^0/(\sigma + \mu_{fu})$, $F_{pu}^0 = \sigma F_u^0/\mu_{fu}$ and $M_u^0 = b_m \psi A_u^0/\mu_{mu}$.

**Theorem.** The Wolbachia-free equilibrium is locally asymptotically stable if $\mathbb{G}_{0u} > 1$ and $\mathcal{R}_0 < 1$.

## Expansion

The infected compartments are $(A_w, F_w, F_{pw}, M_w)$; new infections enter only through $v_w \eta_w F_{pw}$, so $J_{\mathcal{F}} J_{\mathcal{V}}^{-1}$ at the Wolbachia-free state has the single nonzero eigenvalue $\mathbb{G}_{0w}/\mathbb{G}_{0u}$, because the oviposition factor $1 - A_u^0/K_a$ equals $1/\mathbb{G}_{0u}$. Here $J_{\mathcal{F}}$ and $J_{\mathcal{V}}$ are the Jacobians, with respect to the infected compartments, of the new-infection terms and of the transition terms. Stability follows from the Jacobian at the equilibrium.

## Sources

- Zhuolin Qu, Ling Xue, James M. Hyman, "Modeling the Transmission of Wolbachia in Mosquitoes for Controlling Mosquito-Borne Diseases", SIAM Journal on Applied Mathematics 78 (2018), 826–852, <https://doi.org/10.1137/17m1130800>. Published version of arXiv:1708.03025, cited next; locators there refer to the arXiv version.
- Zhuolin Qu, Ling Xue, James M. Hyman, "Modeling the transmission of Wolbachia in mosquitoes for controlling mosquito-borne diseases", arXiv (2017). Section 4 (stability of the Wolbachia-free equilibrium). <https://doi.org/10.48550/arXiv.1708.03025>
