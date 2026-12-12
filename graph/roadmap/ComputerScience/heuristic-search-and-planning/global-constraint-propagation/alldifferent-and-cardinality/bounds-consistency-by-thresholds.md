# Threshold propagation enforces bounds consistency of ALLDIFFERENT

Let $X_1,\ldots,X_n$ be distinct variables with nonempty domains $D_i\subseteq\{1,\ldots,d\}$, where $n,d\ge 1$. For $1\le k\le d$, use the Boolean tests $B_{ik}=1\Longleftrightarrow X_i\le k$, with $B_{i0}=0$. For $1\le l\le u\le d$ with $u-l<n$, define the Boolean $A_{ilu}$ by $A_{ilu}=1\Longleftrightarrow (B_{i,l-1}=0\land B_{iu}=1)$ and impose $\sum_{i=1}^{n}A_{ilu}\le u-l+1$.

Enforcing bounds consistency on each of these constraints to a common fixed point enforces bounds consistency of ALLDIFFERENT on the original variables. At a nonfailed fixed point, each endpoint $v\in\{\min D_i,\max D_i\}$ extends to a tuple of pairwise different values with $X_i=v$ and $X_j\in[\min D_j,\max D_j]$ for $j\ne i$.

The total propagation time down any one search branch is $O(nd^2)$, using bound-change wake-ups, constant cost per propagation of a reified test, and $O(n)$ total incremental propagation per capacity inequality on that branch.

## Depends on

- [The ALLDIFFERENT constraint](alldifferent-constraint.md): the conclusion concerns the original variables.
- [Threshold decomposition](threshold-decomposition.md): the three families of local constraints.
- [Bounds and range consistency](../bounds-and-range-consistency.md): defines the consistency imposed locally and obtained globally.

## Proof depends on

- [Hall-interval exclusion](hall-interval-exclusion.md): the Hall values are unavailable to an outside variable.
- [Boolean interval capacity consistency](boolean-interval-capacity-consistency.md): bounds consistency suffices on each sum of indicators.
- [The Hall-interval criterion for bounds consistency](hall-interval-bounds-criterion.md): accounts for completeness of endpoint pruning and for overload.

## Expansion

Bessiere et al. use the same tight capacity as in the membership argument. For an outside variable, forcing $A_{ilu}=0$ excludes an endpoint in $[l,u]$ through the threshold tests: a lower endpoint in the interval is raised past $u$, or an upper endpoint in it is lowered below $l$. In their Example 1 the interval $[3,4]$ lies strictly inside the remaining domains $[2,5]$ of the second and fourth variables. Bounds consistency leaves these domains at $[2,5]$ rather than cutting out the two interior values.

In the proof's cost count, the $O(nd)$ threshold comparisons can each wake $O(d)$ times down a branch. The $O(nd^2)$ Boolean constraints defining interval membership from thresholds each wake only $O(1)$ times.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska, C.-G. Quimper and T. Walsh, [“Decompositions of All Different, Global Cardinality and Related Constraints”](https://www.ijcai.org/Proceedings/09/Papers/077.pdf), IJCAI 2009, §2 (bounds consistency; branch costs) and §3, Example 1, equations (2)–(4) and Theorem 2 with proof, pp. 420–421. See also the [authors' preprint, version 1](https://arxiv.org/abs/0905.3755v1), §3.
