# Varian homothetic axiom of revealed preference

Finite price–quantity data can be rationalized by a continuous, monotone, concave utility that is linearly homogeneous and positive away from zero exactly when every cycle of expenditure ratios has product at least one. Equivalently, a system of linear inequalities in positive utility numbers is solvable.

**Setting.** Data $(p^t,q^t)$, $t=1,\dots,T$, $T\ge1$, with $p^t\in\mathbb{R}^N_{++}$ and $q^t\in\mathbb{R}^N_+\setminus\{0\}$. A rationalizer is a continuous, nondecreasing, concave, linearly homogeneous $f:\mathbb{R}^N_+\to\mathbb{R}_+$, positive on $\mathbb{R}^N_+\setminus\{0\}$, such that $p^t\cdot q\le p^t\cdot q^t$ implies $f(q)\le f(q^t)$.

**Theorem (Varian 1983).** The following are equivalent:

1. a rationalizer exists;
2. HARP: for every sequence $t_1,\dots,t_k$ with $t_{k+1}=t_1$,

    $$
    \prod_{j=1}^k\frac{p^{t_j}\cdot q^{t_{j+1}}}{p^{t_j}\cdot q^{t_j}}\ge 1;
    $$

3. there are $U_1,\dots,U_T>0$ with $U_s\le U_t\,p^t\cdot q^s/p^t\cdot q^t$ for all $s,t$.

If (3) holds, $f(q)=\min_t U_t\,p^t\cdot q/p^t\cdot q^t$ is a rationalizer with $f(q^t)=U_t$.

## Expansion

- (1) implies (3): set $U_t=f(q^t)$ and scale $q^s$ onto the budget at $p^t$, using linear homogeneity.
- (3) implies (2): multiply the inequalities around a cycle and cancel the positive $U$'s.
- (2) implies (3): take logarithms; HARP says the weighted graph has no negative cycle, so shortest-path potentials solve the difference constraints.
- (3) implies (1): verify the minimum formula is continuous, nondecreasing, concave, linearly homogeneous, attains $U_s$ at $q^s$ and rationalizes the data.

## Depends on

- [Revealed preference relations](../demand-systems-and-integrability/revealed-preference-relations.md)
- [Budget set of nonnegative bundles](../../budget-sets/nonneg-budget-set.md)

## Proof depends on

None.

## Sources

- [Varian (1983), Non-Parametric Tests of Consumer Behaviour, The Review of Economic Studies 50, 99–110](https://doi.org/10.2307/2296957)
