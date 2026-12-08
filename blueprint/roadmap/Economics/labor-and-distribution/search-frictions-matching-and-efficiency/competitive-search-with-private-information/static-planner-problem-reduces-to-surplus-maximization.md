
# The static planner problem reduces to surplus maximization under a free-entry inequality

In the [static economy with private disutility](static-competitive-search-economy-with-private-disutility.md), write

$$J(\hat v, \theta) = m(\theta) \int_{\underline v}^{\hat v} (y - v - b)\, dF(v) + b - \theta k$$

for the expected surplus of a cutoff $\hat v \in \mathbb R$ and tightness $\theta \ge 0$, and

$$S = \{ (\hat v, \theta) : m(\theta) F(\hat v) (y - \hat v - b) \ge \theta k \}$$

for the free-entry inequality set. Then, for the [constrained efficient allocation](constrained-efficient-allocation-in-the-static-economy.md) problem:

1. every feasible allocation $(c, C^U, \hat v, \theta)$ has $(\hat v, \theta) \in S$ and welfare at most $J(\hat v, \theta)$;
2. for every $(\hat v, \theta) \in S$, the allocation with $C^U = b + m(\theta) F(\hat v)(y - \hat v - b) - \theta k$ and $c = \hat v + C^U$ is feasible and has welfare exactly $J(\hat v, \theta)$; when $(\hat v, \theta)$ satisfies the inequality with equality, this allocation has $C^U = b$ and $c = \hat v + b$.

Hence an allocation is constrained efficient if and only if its $(\hat v, \theta)$ maximizes $J$ over $S$ and its resource constraint holds with equality, and the supremum of welfare over feasible allocations is $\sup_S J$.

## Depends on

- [Static competitive search economy with private match-specific disutility](static-competitive-search-economy-with-private-disutility.md)
- [Constrained efficient allocation in the static economy](constrained-efficient-allocation-in-the-static-economy.md)

## Proof depends on

The proof is algebra on the definitions; it cites no outside theorem. Write $P = m(\theta) F(\hat v)$ and $I = m(\theta) \int_{\underline v}^{\hat v} v\, dF(v)$, so that $\mathcal W = P c - I + (1 - P) C^U = P (c - C^U) + C^U - I$ and $J = P (y - b) - I + b - \theta k$. *Part 1.* With $\hat v = c - C^U$, the resource constraint reads $P \hat v + C^U \le P (y - b) + b - \theta k$. Subtracting $I$ from both sides gives $\mathcal W \le J$. Rearranged, it gives $P (y - \hat v - b) \ge \theta k + (C^U - b) \ge \theta k$, using $C^U \ge b$; so $(\hat v, \theta) \in S$. *Part 2.* Put $s = P (y - \hat v - b) - \theta k \ge 0$, $C^U = b + s \ge b$ and $c = \hat v + C^U$. Then participation holds by construction, and

$$P \hat v + C^U = P \hat v + b + P (y - \hat v - b) - \theta k = P (y - b) + b - \theta k,$$

so the resource constraint holds with equality and $\mathcal W = P \hat v + C^U - I = J$. If $s = 0$ then $C^U = b$. *The consequence.* By part 1 every feasible welfare is at most $\sup_S J$, and by part 2 every value $J(\hat v, \theta)$ with $(\hat v, \theta) \in S$ is attained. A feasible allocation therefore attains the maximum exactly when $\mathcal W = J(\hat v, \theta) = \sup_S J$; by the computation in part 1, $\mathcal W = J$ holds exactly when the resource constraint binds.

## Sources
- V. Guerrieri, "Inefficient unemployment dynamics under asymmetric information", *Journal of Political Economy* 116(4):667–708, 2008, <https://doi.org/10.1086/591910> (version read: the typeset journal article on the author's site, <https://voices.uchicago.edu/veronicaguerrieri/files/2020/09/inefficient-unemployment.pdf>): Section II.B, the reduction of Definition 2 to problem (P2) with constraint (9), and the argument before Proposition 2 that keeping $C^U$ at its lower bound $b$ relaxes (9); the free-entry inequality is (A2) in the proof of Lemma 1.
