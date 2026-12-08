# Border's theorem and BIC–DIC equivalence for ranked items

There are $n$ agents with types drawn independently from a distribution $F$ on $[0, 1]$ with a positive density, and $n$ objects of qualities $0 \le q_1 \le \dots \le q_n = 1$; an allocation gives each agent at most one object, each object to at most one agent, and an agent of type $\theta$ who gets quality $q$ and pays $t$ has utility $\theta q - t$. For a symmetric allocation rule let $\phi$ be the interim expected quality of an agent given his type and $\psi(s) = \phi(F^{-1}(s))$ its quantile form, and let $\psi^\ast(s) = \sum_{k=1}^n q_k \binom{n-1}{k-1} s^{k-1}(1 - s)^{n-k}$ be that of the assortative allocation. Then, with weak majorization as in [majorization](majorization-and-sets-of-mean-preserving-spreads-and-contractions.md):

1. a symmetric non-decreasing interim allocation $\phi$ is induced by some allocation rule if and only if $\psi \prec_w \psi^\ast$;
2. for every symmetric Bayesian incentive compatible mechanism there is a symmetric dominant-strategy incentive compatible mechanism giving every agent the same interim utility and the same social surplus.

## Depends on

- [Majorization and sets of mean-preserving spreads and contractions](majorization-and-sets-of-mean-preserving-spreads-and-contractions.md)

## Proof depends on

- [Extreme points of weakly majorized functions](extreme-points-of-weakly-majorized-functions.md)
- [Sets of majorized functions are compact and convex](sets-of-majorized-functions-are-compact-and-convex.md)

## Sources

- A. Kleiner, B. Moldovanu and P. Strack, "Extreme points and majorization: economic applications", *Econometrica* 89(4) (2021), 1557–1593, <https://doi.org/10.3982/ECTA18312>: Section 2.1, the ranked-items model and Theorem 3. The source implements each extreme point of $\mathrm{MPS}_w(\psi^\ast)$ by a dominant-strategy mechanism and randomizes over them through Proposition 1.
