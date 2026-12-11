
# Constrained efficient allocation in the static economy with private disutility

In the [static competitive search economy with private match-specific disutility](static-competitive-search-economy-with-private-disutility.md), a planner faces the same frictions: it does not observe a matched worker's disutility, cannot force a worker to accept a job, and cannot tell unemployed workers who rejected a job from those never matched. An *allocation* is a consumption level $c$ for employed workers, a consumption level $C^U$ for unemployed workers, a hiring cutoff $\hat v \in \mathbb R$ and a market tightness $\theta \ge 0$. It is *feasible* if

- (participation) $\hat v = c - C^U$: a matched worker of disutility $v$ accepts exactly when $c - v \ge C^U$;
- (limited commitment) $C^U \ge b$;
- (resources)

    $$m(\theta) F(\hat v) (c - C^U) + C^U \le m(\theta) F(\hat v) (y - b) + b - \theta k.$$

Its *welfare* is the workers' ex ante utility

$$\mathcal W(c, C^U, \hat v, \theta) = m(\theta) \int_{\underline v}^{\hat v} (c - v)\, dF(v) + \bigl[ 1 - m(\theta) F(\hat v) \bigr] C^U.$$

A *constrained efficient allocation* is a feasible allocation of maximal welfare. Here $\int_{\underline v}^{\hat v} g\, dF$ is $0$ when $\hat v < \underline v$.

## Depends on

- [Static competitive search economy with private match-specific disutility](static-competitive-search-economy-with-private-disutility.md)

## Proof depends on

None: this page is a definition and states no result to prove.

## Sources
- V. Guerrieri, "Inefficient unemployment dynamics under asymmetric information", *Journal of Political Economy* 116(4):667–708, 2008, <https://doi.org/10.1086/591910> (version read: the typeset journal article on the author's site, <https://voices.uchicago.edu/veronicaguerrieri/files/2020/09/inefficient-unemployment.pdf>): Section II.B, participation constraint (6), resource constraint (7), welfare (8) and Definition 2. The source restricts the planner to a flat consumption level and a cutoff hiring rule and shows in Section IV that this is without loss of generality.
