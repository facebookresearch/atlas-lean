# Binary switch model of threshold-dependent growth

The binary switch model gives the per-capita growth rate $\frac{1}{C}\frac{dC}{dt}$ at density $C \in [0, 1]$, for a threshold $M \in \{0, \dots, 5\}$, rates $r, R \ge 0$ and death fractions $\alpha, \beta \in [0, 1]$:

$$\frac{1}{C}\frac{dC}{dt} = r\sum_{j=0}^{M} \binom5j C^j (1-C)^{6-j}\Bigl[1 - \frac{6\alpha}{6-j}\Bigr] + \mathbf 1(M \le 4)\, R\sum_{j=M+1}^{5} \binom5j C^j (1-C)^{6-j}\Bigl[1 - \frac{6\beta}{6-j}\Bigr] - R\beta C^6, \tag{4}$$

The indicator $\mathbf 1(M \le 4)$ is $1$ if $M \le 4$ and $0$ if $M = 5$.

**Logistic reduction.** If there is no switch, $r = R$ and $\alpha = \beta$, then for every $M$

$$\frac{dC}{dt} = rC(1 - \alpha - C).$$

For $r > 0$ and $\alpha < 1$ this is logistic growth with intrinsic rate $r(1-\alpha)$ and carrying capacity $1 - \alpha$. For $\alpha = 1$ it is $dC/dt = -rC^2$, and for $r = 0$ it vanishes identically.

## Depends on

This node has no prerequisites.

## Proof depends on

None beyond the statement prerequisites; this page is a definition.

## Expansion

For the logistic reduction use $\binom5j \frac{6}{6-j} = \binom6j$ and the binomial theorem: $\sum_{j=0}^5 \binom5j C^j(1-C)^{5-j} = 1$ and $\sum_{j=0}^5 \binom6j C^j(1-C)^{5-j} = (1 - C^6)/(1 - C)$. With $R = r$ and $\beta = \alpha$ the two sums of (4) combine into one over $j = 0, \dots, 5$, so the per-capita rate is $r(1 - C) - r\alpha(1 - C^6) - r\alpha C^6 = r(1 - \alpha) - rC$, which gives $dC/dt = rC(1 - \alpha - C)$ without dividing by $1 - \alpha$. Where $r > 0$ and $\alpha < 1$, the reduced equation is the logistic equation, whose [explicit solution](../../../../logistic-growth-equation/logistic.md) then applies.

## Remarks

The source's claims beyond the statement above. On the continuum limit of the agent-based model on a hexagonal lattice, which defines the per-capita rate: "As the individual dynamics of the stochastic agent-based model are difficult to analyse mathematically, we examine the continuum limit per-capita growth rate as a means of representing the average dynamics of the spatially uniform population, noting that there is good agreement between these two modelling approaches (Fig. 3)." (Section 2, before equation (1)). On the equilibria: "Since the right-hand side of (4) is a sixth-degree polynomial, a maximum of six equilibria can be present in (0, 1], but explicit expressions for the solutions of the polynomial cannot be determined in general. We will show that in the Binary Switch Model, a maximum of three equilibria can be present in (0, 1]." (Section 2, before "Case 1"). And: "To summarise, we determine that in Case 3 when $M \in \{1, 2, 3, 4\}$, and $\beta \in [0, (5 - M)/6)$, a diverse family of Allee effects can be found. Among these Allee effects are: the Weak Allee effect, the Extinction regime, the Strong Allee effect, and a Hyper-Allee effect parameter regime with three distinct equilibria in (0, 1]. […] In all of these cases, there are between zero and three equilibria in the interval (0, 1]." (end of Section 2, Case 3). The source is a peer-reviewed article.

## Sources

- N. T. Fadai and M. J. Simpson, *Population dynamics with threshold effects give rise to a diverse family of Allee effects*, Bull. Math. Biol. (2020), <https://doi.org/10.1007/s11538-020-00756-5>, PMCID PMC7292819 (Section 2, equation (4)).
