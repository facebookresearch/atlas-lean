# Only resistant homogeneous equilibria are stable

This page concerns a model of adult mosquitoes in which insecticide resistance is inherited by Mendelian rules and *Wolbachia* infection maternally, under releases of infected adults. It asks which equilibria of the model without releases are stable.

Consider adult mosquito populations $A^\eta_i$, where $\eta \in \{U, W\}$ indicates uninfected or *Wolbachia*-infected and $i \in \{1,2,3\}$ the genotype $(r,r)$, $(r,s)$, $(s,s)$ at an insecticide-resistance locus with resistant allele $r$ and susceptible allele $s$; $A=(A^U_1,A^U_2,A^U_3,A^W_1,A^W_2,A^W_3)$ is the state and $|A|$ the sum of its components. Resistance is inherited by Mendelian rules, *Wolbachia* is inherited maternally with cytoplasmic incompatibility (crosses of uninfected females with infected males are sterile), births depend on the population level $b$ through the per-capita recruitment rates $m^\eta_i(b)=\nu\omega^\eta/(\hat\mu^\eta_i(b)+\nu)$, where $\omega^\eta>0$ is the fertility, $\nu>0$ the maturation rate and $\hat\mu^\eta_i$ the density-dependent pre-adult mortality, adults die at constant rates $\mu^\eta_i>0$, and a locally integrable control $v_A=(v_{A1},v_{A2},v_{A3})\ge0$ releases infected adults of each genotype. The populations evolve by

$$\dot A^\eta_i=m^\eta_i\big(b^*(\alpha(A))\big)\,\alpha^\eta_i(A)-\mu^\eta_iA^\eta_i+\delta^W_\eta\,v_{Ai},$$

where $\delta^W_W=1$ and $\delta^W_U=0$. Here $e^U,e^W$ are the unit vectors of $\mathbb R^2$, $e_1,e_2,e_3$ those of $\mathbb R^3$, $\otimes$ is the Kronecker product, and $\alpha(A)=\sum_{\eta,i}\alpha^\eta_i(A)\,e^\eta\otimes e_i$, where $\alpha^\eta_i(A)=A^{\mathsf T}(G^\eta\otimes G_i)A/|A|\ge0$ is the mating term producing offspring of infection status $\eta$ and genotype $i$ (Mendelian inheritance with complete cytoplasmic incompatibility), with $G^U=e^U(e^U)^{\mathsf T}$, $G^W=(1,1)^{\mathsf T}(e^W)^{\mathsf T}$, $u_r=(1,\tfrac12,0)^{\mathsf T}$, $u_s=(0,\tfrac12,1)^{\mathsf T}$, $G_1=u_ru_r^{\mathsf T}$, $G_2=u_ru_s^{\mathsf T}+u_su_r^{\mathsf T}$, $G_3=u_su_s^{\mathsf T}$, and $\alpha(0)=0$. The map $b^*$ gives the pre-adult population level: for $B=\sum_{\eta,i}B^\eta_i\,e^\eta\otimes e_i\in\mathbb R^6_+$, $b^*(B)$ is the unique $b\ge0$ with $b=\sum_{\eta,i}\omega^\eta B^\eta_i/(\hat\mu^\eta_i(b)+\nu)$, and at adult state $A$ the level is $b^*(\alpha(A))$. The page assumes that this equation has exactly one solution $b\ge0$ for every $B\in\mathbb R^6_+$.

**Standing assumptions.** For $\eta\in\{U,W\}$ and $i,i'\in\{1,2,3\}$: each $\hat\mu^\eta_i:\mathbb R_+\to\mathbb R_+$ is increasing and unbounded; $i<i'$ implies $\hat\mu^\eta_i\le\hat\mu^\eta_{i'}$ and $\mu^\eta_i\le\mu^\eta_{i'}$ (resistant genotypes are fitter); $\hat\mu^U_i\le\hat\mu^W_i$ and $\mu^U_i\le\mu^W_i$ (infection is costly); and $\mu^U_1<\mu^W_2$.

**Additional assumptions.** The source's proof of this result uses two further hypotheses, which this page assumes. First, both resistant homozygous populations are viable: $\lim_{c\to0^+}m^\eta_1\big(b^*(c\,(e^\eta\otimes e_1))\big)>\mu^\eta_1$ for $\eta\in\{U,W\}$ (Section 4, hint of proof of Theorem 5: "the assumed viability of the resistant populations"). Second, the fitness orderings of the recruitment rates are strict, as the source deduces them (its Section II-C): for every $b\ge0$, $\eta\in\{U,W\}$ and $i\in\{1,2,3\}$, $m^\eta_1(b)>m^\eta_2(b)>m^\eta_3(b)$ (resistant genotypes recruit strictly more) and $m^U_i(b)>m^W_i(b)$ (infection strictly lowers recruitment). Section II-C prints the recruitment ordering with the index direction reversed; the page uses the direction that follows from the definition of $m^\eta_i$ in Section II-B. The statement is therefore narrower than Theorem 5 as the source states it (Section 4), under the standing assumptions alone.

A state is *monomorphic* if only one allele is present, that is, every genotype present is $(r,r)$ or every genotype present is $(s,s)$, and *homogeneous* if only one infection status is present, that is, $A^W_1=A^W_2=A^W_3=0$ or $A^U_1=A^U_2=A^U_3=0$. Consider the model without releases, $v_A\equiv0$, and its equilibria (constant solutions), including the extinction equilibrium $A=0$. For $\eta\in\{U,W\}$, $A^{\eta*}_r$ is the unique positive solution $c$ of $m^\eta_1\big(b^*(c\,(e^\eta\otimes e_1))\big)=\mu^\eta_1$, when it exists, so that $A^{\eta*}_r(e^\eta\otimes e_1)$ is the equilibrium at which only $(r,r)$ adults of infection status $\eta$ are present.

**Theorem.** All equilibria are unstable except the two homogeneous resistant monomorphic equilibria $A^{\eta*}_r(e^\eta \otimes e_1)$, $\eta \in \{U, W\}$, which are locally asymptotically stable when they exist.

## Remarks

The source's claims beyond the statement above. From any initial state whose uninfected adults include two different genotypes, the uninfected population becomes asymptotically resistant: $|A^U|$ stays bounded, $A^U_1/|A^U|$ tends to $1$ and $A^U_2$, $A^U_3$ tend to $0$ (Section V, Proposition 7).

## Depends on

- [At most six monomorphic equilibria](at-most-six-monomorphic-equilibria.md)

## Proof depends on

None.

## Sources

- Pastor Pérez Estigarribia, Pierre-Alexandre Bliman and Christian Schaerer, *Modelling and control of Mendelian and maternal inheritance for biological control of dengue vectors*, arXiv:2011.07766, the controlled model of Section 2, Theorem 5 (Section 4). <https://doi.org/10.48550/arXiv.2011.07766> Published version: ECC 2021 - European Control Conference, Jun 2021, Rotterdam / Virtual, Netherlands.
