# Stability of the complete-infection equilibrium

This page concerns a stage-structured model of uninfected and Wolbachia-infected mosquitoes with cytoplasmic incompatibility and perfect maternal transmission. It asks when the complete-infection equilibrium, where every mosquito carries Wolbachia, is stable against small perturbations.

**Model.** Uninfected ($u$) and Wolbachia-infected ($w$) mosquitoes are tracked as eggs $E$, larvae/pupae $L$, adult males $M$ and adult females $F$. A dot denotes the derivative in time:

$$\begin{aligned}
\dot M_j&=b_m\psi L_j-\mu_{mj}M_j, &\dot F_j&=b_f\psi L_j-\mu_{fj}F_j\quad(j=u,w),\\
\dot E_u&=\phi_u\,\mathcal M_u\,F_u+\phi_w v_u F_w-(\delta+\mu_{eu})E_u, &\dot E_w&=v_w\phi_w F_w-(\delta+\mu_{ew})E_w,\\
\dot L_j&=\delta\,\mathcal K\,E_j-(\psi+\mu_l)L_j, &\mathcal K&=1-\frac{L_u+L_w}{K_l},
\end{aligned}$$

where $\mathcal M_u=M_u/(M_u+M_w)$ is the probability that an uninfected female mates with an uninfected male (complete cytoplasmic incompatibility: uninfected females mated to infected males lay no viable eggs), $v_w\in(0,1]$ is the maternal transmission fraction (the fraction of infected eggs among the eggs of infected females), $v_u=1-v_w$, $b_f$ and $b_m$ are the fractions of emerging larvae that become females and males, $b_f+b_m=1$, $\psi$ is the emergence rate, $\delta$ the hatching rate, $\phi_u,\phi_w$ the egg-laying rates of uninfected and infected females, $K_l$ the carrying capacity of the larval/pupal stage, and $\mu_{mj}$, $\mu_{fj}$, $\mu_{eu},\mu_{ew}$ and $\mu_l$ the death rates of males, females, eggs and larvae/pupae.

**Next-generation number.**

$$G_0^w=v_w\,\frac{b_f\psi}{\psi+\mu_l}\cdot\frac{\delta}{\delta+\mu_{ew}}\cdot\frac{\phi_w}{\mu_{fw}},$$

the expected number of same-type female offspring per female per generation in a near-empty habitat.

**Complete-infection equilibrium.** With perfect maternal transmission $v_w=1$ (so $v_u=0$), the complete-infection equilibrium has all uninfected compartments equal to zero and $L_w^c=K_l(1-1/G_0^w)$ (exists iff $G_0^w>1$). The other compartments are proportional to $L_w^c$ (e.g. $F_w^c=b_f\psi L_w^c/\mu_{fw}$). For $v_w<1$ there is no complete-infection equilibrium, since $E_u=L_u=F_u=M_u=0$ and $F_w>0$ give $\dot E_u=\phi_wv_uF_w>0$ (the source: "During imperfect maternal transmission, $v_w<1$, ... the CIE cannot be achieved").

**Theorem.** With perfect maternal transmission $v_w=1$ (so $v_u=0$), the complete-infection equilibrium is locally asymptotically stable if $G_0^w>1$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Stability is proved by block-triangular Jacobians of Metzler type: a Metzler block $\begin{pmatrix}A&B\\C&D\end{pmatrix}$ is stable iff $A$ and the Schur complement $D-CA^{-1}B$ are, and the relevant Schur complement reduces to $\mu_{fw}(1/G_0^w-1)$, negative iff $G_0^w>1$.

## Sources

- Florez D, Young AJ, Bernabé KJ, Hyman JM, Qu Z, "Modeling Sustained Transmission of *Wolbachia* among *Anopheles* Mosquitoes: Implications for Malaria Control in Haiti", *Tropical Medicine and Infectious Disease* 8 (2023) 162, Theorem 2 (Section 2.2.3), <https://doi.org/10.3390/tropicalmed8030162>, PMCID PMC10056903.
