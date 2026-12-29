# Infection by release of susceptible infected

This page concerns a model of adult mosquitoes in which insecticide resistance is inherited by Mendelian rules and *Wolbachia* infection maternally, under releases of infected adults. It asks whether a state-feedback release of infected susceptible homozygotes drives every population to full *Wolbachia* infection.

Consider adult mosquito populations $A^\eta_i$, where $\eta \in \{U, W\}$ indicates uninfected or *Wolbachia*-infected and $i \in \{1,2,3\}$ the genotype $(r,r)$, $(r,s)$, $(s,s)$ at an insecticide-resistance locus with resistant allele $r$ and susceptible allele $s$; $A=(A^U_1,A^U_2,A^U_3,A^W_1,A^W_2,A^W_3)$ is the state and $|A|$ the sum of its components. Resistance is inherited by Mendelian rules, *Wolbachia* is inherited maternally with cytoplasmic incompatibility (crosses of uninfected females with infected males are sterile), births depend on the population level $b$ through the per-capita recruitment rates $m^\eta_i(b)=\nu\omega^\eta/(\hat\mu^\eta_i(b)+\nu)$, where $\omega^\eta>0$ is the fertility, $\nu>0$ the maturation rate and $\hat\mu^\eta_i$ the density-dependent pre-adult mortality, adults die at constant rates $\mu^\eta_i>0$, and a locally integrable control $v_A=(v_{A1},v_{A2},v_{A3})\ge0$ releases infected adults of each genotype. The populations evolve by

$$\dot A^\eta_i=m^\eta_i\big(b^*(\alpha(A))\big)\,\alpha^\eta_i(A)-\mu^\eta_iA^\eta_i+\delta^W_\eta\,v_{Ai},$$

where $\delta^W_W=1$ and $\delta^W_U=0$. Here $e^U,e^W$ are the unit vectors of $\mathbb R^2$, $e_1,e_2,e_3$ those of $\mathbb R^3$, $\otimes$ is the Kronecker product, and $\alpha(A)=\sum_{\eta,i}\alpha^\eta_i(A)\,e^\eta\otimes e_i$, where $\alpha^\eta_i(A)=A^{\mathsf T}(G^\eta\otimes G_i)A/|A|\ge0$ is the mating term producing offspring of infection status $\eta$ and genotype $i$ (Mendelian inheritance with complete cytoplasmic incompatibility), with $G^U=e^U(e^U)^{\mathsf T}$, $G^W=(1,1)^{\mathsf T}(e^W)^{\mathsf T}$, $u_r=(1,\tfrac12,0)^{\mathsf T}$, $u_s=(0,\tfrac12,1)^{\mathsf T}$, $G_1=u_ru_r^{\mathsf T}$, $G_2=u_ru_s^{\mathsf T}+u_su_r^{\mathsf T}$, $G_3=u_su_s^{\mathsf T}$, and $\alpha(0)=0$. The map $b^*$ gives the pre-adult population level: for $B=\sum_{\eta,i}B^\eta_i\,e^\eta\otimes e_i\in\mathbb R^6_+$, $b^*(B)$ is the unique $b\ge0$ with $b=\sum_{\eta,i}\omega^\eta B^\eta_i/(\hat\mu^\eta_i(b)+\nu)$, and at adult state $A$ the level is $b^*(\alpha(A))$. The page assumes that this equation has exactly one solution $b\ge0$ for every $B\in\mathbb R^6_+$.

**Standing assumptions.** For $\eta\in\{U,W\}$ and $i,i'\in\{1,2,3\}$: each $\hat\mu^\eta_i:\mathbb R_+\to\mathbb R_+$ is increasing and unbounded; $i<i'$ implies $\hat\mu^\eta_i\le\hat\mu^\eta_{i'}$ and $\mu^\eta_i\le\mu^\eta_{i'}$ (resistant genotypes are fitter); $\hat\mu^U_i\le\hat\mu^W_i$ and $\mu^U_i\le\mu^W_i$ (infection is costly); and $\mu^U_1<\mu^W_2$.

Assume in addition that both resistant homozygous populations are viable: $\lim_{c\to0^+}m^\eta_1\big(b^*(c\,(e^\eta\otimes e_1))\big)>\mu^\eta_1$ for $\eta\in\{U,W\}$. Let $A^{W*}_r$ be the unique positive solution $c$ of $m^W_1\big(b^*(c\,(e^W\otimes e_1))\big)=\mu^W_1$; the *Wolbachia*-infected resistant equilibrium $A^{W*}_r(e^W\otimes e_1)$ is the state in which only infected $(r,r)$ adults are present. Let $b^{**}=b^*\big(A^{W*}_r(e^W\otimes e_1)\big)$ be the population level at the infected resistant homozygote equilibrium. For $\eta\in\{U,W\}$ write $|A^\eta|=A^\eta_1+A^\eta_2+A^\eta_3$, $\tilde\mu^\eta=\sum_i\mu^\eta_iA^\eta_i/|A^\eta|$ and $\tilde m^\eta=\sum_im^\eta_i(b^*(\alpha(A)))\,\alpha^\eta_i(A)/\sum_i\alpha^\eta_i(A)$ (mean mortality and recruitment rates, evaluated along the solution at time $t$), and $|z|_+=\max\{z,0\}$. Write (18) for the feedback law that releases infected resistant homozygotes,

$$v_{A1}(t)=\Big|\tilde m^U(t)\frac{|A^U|}{|A^U|+|A^W|}-\tilde\mu^U(t)-\big(\tilde m^W(t)-\tilde\mu^W(t)\big)+\varepsilon\Big|_+\,|A^W|,\qquad v_{A2}=v_{A3}=0,$$

with a constant $\varepsilon>0$.

**Theorem.** If $v_{A1}\not\equiv0$ (a hypothesis of the [release of resistant infected](infection-by-release-of-resistant-infected.md) that the source keeps by reference, assuming "the setting of Theorem 8": infected resistant homozygotes are released at some times) and, for all large enough $t$, infected adults are released as releases of infected susceptible homozygotes by the law (19), which is (18) with the release put in $v_{A3}$ instead ($v_{A1}=v_{A2}=0$), under $\mu^U_1+m^W_3(b^{**})-\mu^W_3>0$ and $\varepsilon\in\big(0,\mu^U_1+m^W_3(b^{**})-\mu^W_3\big)\cap(0,\mu^U_1)$, then every solution converges to the *Wolbachia*-infected resistant equilibrium $A^{W*}_r(e^W \otimes e_1)$, and $v_A\equiv0$ after a finite time.

## Depends on

- [Infection by release of resistant infected](infection-by-release-of-resistant-infected.md)

## Proof depends on

None.

## Sources

- Pastor Pérez Estigarribia, Pierre-Alexandre Bliman and Christian Schaerer, *Modelling and control of Mendelian and maternal inheritance for biological control of dengue vectors*, arXiv:2011.07766, the controlled model of Section 2, Theorem 9 (Section 5). <https://doi.org/10.48550/arXiv.2011.07766> Published version: ECC 2021 - European Control Conference, Jun 2021, Rotterdam / Virtual, Netherlands.
