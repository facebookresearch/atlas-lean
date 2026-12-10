# Stability of the infection-free equilibrium

This page concerns a stage-structured model of uninfected and Wolbachia-infected mosquitoes with cytoplasmic incompatibility and maternal transmission. It asks when the infection-free equilibrium, where only uninfected mosquitoes are present, resists a small introduction of Wolbachia-infected mosquitoes.

**Model.** Uninfected ($u$) and Wolbachia-infected ($w$) mosquitoes are tracked as eggs $E$, larvae/pupae $L$, adult males $M$ and adult females $F$. A dot denotes the derivative in time:

$$\begin{aligned}
\dot M_j&=b_m\psi L_j-\mu_{mj}M_j, &\dot F_j&=b_f\psi L_j-\mu_{fj}F_j\quad(j=u,w),\\
\dot E_u&=\phi_u\,\mathcal M_u\,F_u+\phi_w v_u F_w-(\delta+\mu_{eu})E_u, &\dot E_w&=v_w\phi_w F_w-(\delta+\mu_{ew})E_w,\\
\dot L_j&=\delta\,\mathcal K\,E_j-(\psi+\mu_l)L_j, &\mathcal K&=1-\frac{L_u+L_w}{K_l},
\end{aligned}$$

where $\mathcal M_u=M_u/(M_u+M_w)$ is the probability that an uninfected female mates with an uninfected male (complete cytoplasmic incompatibility: uninfected females mated to infected males lay no viable eggs), $v_w\in(0,1]$ is the maternal transmission fraction (the fraction of infected eggs among the eggs of infected females), $v_u=1-v_w$, $b_f$ and $b_m$ are the fractions of emerging larvae that become females and males, $b_f+b_m=1$, $\psi$ is the emergence rate, $\delta$ the hatching rate, $\phi_u,\phi_w$ the egg-laying rates of uninfected and infected females, $K_l$ the carrying capacity of the larval/pupal stage, and $\mu_{mj}$, $\mu_{fj}$, $\mu_{eu},\mu_{ew}$ and $\mu_l$ the death rates of males, females, eggs and larvae/pupae.

**Next-generation numbers.**

$$G_0^u=\frac{b_f\psi}{\psi+\mu_l}\cdot\frac{\delta}{\delta+\mu_{eu}}\cdot\frac{\phi_u}{\mu_{fu}},\qquad G_0^w=v_w\,\frac{b_f\psi}{\psi+\mu_l}\cdot\frac{\delta}{\delta+\mu_{ew}}\cdot\frac{\phi_w}{\mu_{fw}},$$

the expected number of same-type female offspring per female per generation in a near-empty habitat.

**Infection-free equilibrium.** The infection-free equilibrium has all infected compartments equal to zero and $L_u^0=K_l(1-1/G_0^u)$ (exists iff $G_0^u>1$). The other compartments are proportional to $L_u^0$ (e.g. $F_u^0=b_f\psi L_u^0/\mu_{fu}$).

**Invasion number.** The next-generation matrix of the infected compartments at the infection-free equilibrium gives

$$\mathcal R_0=\frac{G_0^w}{G_0^u}=\frac{v_w\,\mu_{fu}\,\phi_w\,(\delta+\mu_{eu})}{\mu_{fw}\,\phi_u\,(\delta+\mu_{ew})}.$$

**Theorem.** The infection-free equilibrium is locally asymptotically stable if $G_0^u>1$ and $\mathcal R_0<1$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../epidemiology/reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [$R_0$ as a threshold for the linearized infected subsystem](../../../epidemiology/reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)

## Expansion

At the infection-free state the larval density satisfies $\mathcal K=1/G_0^u$, so the infected cohort's effective reproduction is $G_0^w\mathcal K=G_0^w/G_0^u$. This is why $\mathcal R_0$ is a ratio: infected mosquitoes compete for the same larval resource that uninfected mosquitoes have already saturated. Stability is proved by block-triangular Jacobians of Metzler type: a Metzler block $\begin{pmatrix}A&B\\C&D\end{pmatrix}$ is stable iff $A$ and the Schur complement $D-CA^{-1}B$ are, and the relevant Schur complements reduce to $\mu_f(1/G_0-1)$ (with $\mu_f$ and $G_0$ those of the cohort concerned), negative iff $G_0>1$. For wAlbB in Anopheles albimanus at baseline parameters $\mathcal R_0\approx0.68$.

## Sources

- Florez D, Young AJ, Bernabé KJ, Hyman JM, Qu Z, "Modeling Sustained Transmission of *Wolbachia* among *Anopheles* Mosquitoes: Implications for Malaria Control in Haiti", *Tropical Medicine and Infectious Disease* 8 (2023) 162, Theorem 1 (Section 2.2.3), <https://doi.org/10.3390/tropicalmed8030162>, PMCID PMC10056903.
