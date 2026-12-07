# Mean-square stability under genetic fluctuations

This page asks when a linearized gene regulatory network keeps its target phenotype despite random fluctuations of its kinetic parameters caused by heritable genetic variation, with no environmental stimuli acting. It gives a matrix inequality test in terms of a quadratic Lyapunov function.

**Model.** Linearize a gene regulatory network around a target phenotype (shifted to $x_e = 0$) as $\dot x = Ax$, $x \in \mathbb R^n$. Here $x$ is the vector of deviations of the $n$ gene expression levels from the phenotype, and $A$ is the $n \times n$ matrix of nominal kinetic parameters. Heritable kinetic-parameter fluctuations are driven by independent unit white noises $n_l(t)$ (zero mean, unit variance), $l = 1, \dots, L$. Each fluctuation matrix $A_l$ is the $n \times n$ matrix of the standard deviations $\Delta a_{ij}^l$ of the fluctuations of the entries of $A$ caused by the $l$-th random source ($\Delta a_{ij}^l = 0$ when that entry is not affected by $n_l$). Environmental stimuli $v(t)$ would enter through a coupling matrix $B$ as a term $Bv\,dt$; here they are absent ($v = 0$). This gives the Itô system

$$dx = Ax\, dt + \sum_{l=1}^L A_l x\, dw_l, \qquad dw_l = n_l\, dt,$$

where $w_l$ is the Wiener process (Brownian motion) of the $l$-th source. $E$ denotes expectation, $^{\mathsf T}$ the transpose and $|x|$ the Euclidean norm. For a symmetric matrix $M$, $M \succ 0$ means positive definite, $M \preceq 0$ means negative semidefinite and $M \prec 0$ means negative definite. The condition number $\kappa(P)$ of $P \succ 0$ is the ratio of its largest to its smallest eigenvalue.

**Proposition.** If there is $P \succ 0$ with

$$PA + A^{\mathsf T}P + \sum_{l=1}^L A_l^{\mathsf T}PA_l \preceq 0,$$

then, for the network without stimuli ($v = 0$), $E[x^{\mathsf T}Px]$ is non-increasing along solutions despite the parameter fluctuations, so $x_e = 0$ is stable in mean square in the Lyapunov sense ($E|x(t)|^2 \le \kappa(P)\,|x(0)|^2$ with $\kappa(P)$ the condition number of $P$); asymptotic mean-square stability needs the strict inequality $\prec 0$. With $A_l = 0$ this reduces to the Lyapunov inequality $PA + A^{\mathsf T}P \preceq 0$.

The source states Proposition 1 with the non-strict inequality and concludes that the network "is said to be robustly stable in evolution". The page states only what the non-strict inequality gives: $A = A_1 = \dots = A_L = 0$ satisfies it for every $P \succ 0$, yet every state is then an equilibrium and $x(t) = x(0)$ does not return to $x_e = 0$.

## Depends on

None.

## Proof depends on

- [Itô's formula](../../../../../Probability/stochastic-calculus/it-s-formula/ito-formula.md)

## Expansion

For $V(x) = x^{\mathsf T}Px$ and $v = 0$, Itô's formula gives $E\,dV = E\big[x^{\mathsf T}(PA + A^{\mathsf T}P + \sum_l A_l^{\mathsf T}PA_l)x\big]dt$, the extra $A_l^{\mathsf T}PA_l$ terms being the Itô correction from multiplicative noise.

## Sources

- B.-S. Chen, Y.-P. Lin, "On the interplay between the evolvability and network robustness in an evolutionary biological network: a systems biology approach", Evolutionary Bioinformatics (2011), Proposition 1 (Eqs 5–6), <https://doi.org/10.4137/ebo.s8123>, PMCID PMC3210637.
