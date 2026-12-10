# Stimulus attenuation under genetic fluctuations

This page asks when a linearized gene regulatory network, subject both to random kinetic-parameter fluctuations from heritable genetic variation and to environmental stimuli, keeps its phenotype and limits how strongly the stimuli move it. It gives a matrix inequality test and the best attenuation level that this test certifies.

**Model.** Linearize a gene regulatory network around a target phenotype (shifted to $x_e = 0$) as $\dot x = Ax$, $x \in \mathbb R^n$. Here $x$ is the vector of deviations of the $n$ gene expression levels from the phenotype, and $A$ is the $n \times n$ matrix of nominal kinetic parameters. Heritable kinetic-parameter fluctuations are driven by independent unit white noises $n_l(t)$ (zero mean, unit variance), $l = 1, \dots, L$. Each fluctuation matrix $A_l$ is the $n \times n$ matrix of the standard deviations $\Delta a_{ij}^l$ of the fluctuations of the entries of $A$ caused by the $l$-th random source. Environmental stimuli $v(t)$ (external stimuli or molecular noises) enter through the coupling matrix $B$. This gives the Itô system

$$dx = \big(Ax + Bv\big)\,dt + \sum_{l=1}^L A_l x\, dw_l, \qquad dw_l = n_l\, dt,$$

where $w_l$ is the Wiener process (Brownian motion) of the $l$-th source. $E$ denotes expectation, $^{\mathsf T}$ the transpose and $I$ the $n \times n$ identity matrix. For a symmetric matrix $M$, $M \succ 0$ means positive definite and $M \preceq 0$ means negative semidefinite.

**Evolvability level.** For the stimulus-driven network, the attenuation level is the smallest $\rho$ such that, for zero initial state and all $v$,

$$E\int_0^{t_p} x^{\mathsf T}x\, dt \le \rho\, E\int_0^{t_p} v^{\mathsf T}v\, dt,$$

the worst-case energy ratio from environmental stimuli to phenotype deviation up to the present time $t_p$; $1/\rho$ measures environmental robustness of the phenotype.

**Proposition.** If there is $P \succ 0$ with

$$A^{\mathsf T}P + PA + \sum_{l=1}^L A_l^{\mathsf T}PA_l + I + \tfrac1\rho PBB^{\mathsf T}P \preceq 0,$$

then the network tolerates the genetic fluctuations and attenuates environmental stimuli to level $\rho$. The best certified level is $\rho_0 = \min \rho$ subject to this inequality, which by a Schur complement is a linear matrix inequality in $(P, \rho)$.

## Depends on

None.

## Proof depends on

- [Itô's formula](../../../../../Probability/stochastic-calculus/it-s-formula/ito-formula.md)

## Expansion

For $V(x) = x^{\mathsf T}Px$, Itô's formula gives $E\,dV = E\big[x^{\mathsf T}(PA + A^{\mathsf T}P + \sum_l A_l^{\mathsf T}PA_l)x + 2x^{\mathsf T}PBv\big]dt$, the extra $A_l^{\mathsf T}PA_l$ terms being the Itô correction from multiplicative noise. Completing the square in $v$ shows that the joint inequality makes $E[V(x(t_p))] + E\int_0^{t_p}(x^{\mathsf T}x - \rho v^{\mathsf T}v)\,dt \le V(x(0))$, which is the attenuation bound. Because the fluctuation terms $A_l^{\mathsf T}PA_l$ are positive semidefinite and consume part of the stability margin of $A$, larger genetic fluctuations leave less room for the disturbance term and force a larger $\rho$: robustness to genetic variation and the capacity to respond to the environment trade off within the same Lyapunov budget.

## Sources

- B.-S. Chen, Y.-P. Lin, "On the interplay between the evolvability and network robustness in an evolutionary biological network: a systems biology approach", Evolutionary Bioinformatics (2011), Proposition 3 (Eqs 20–21, with Eq 13 for the level ρ), <https://doi.org/10.4137/ebo.s8123>, PMCID PMC3210637.
