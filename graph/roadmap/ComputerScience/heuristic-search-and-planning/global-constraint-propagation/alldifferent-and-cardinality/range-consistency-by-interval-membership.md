# Interval-membership propagation enforces range consistency of ALLDIFFERENT

Let $X_1,\ldots,X_n$ be distinct variables with nonempty domains $D_i\subseteq\{1,\ldots,d\}$, where $n,d\ge 1$. For each integer interval $1\le l\le u\le d$ with $u-l<n$, the decomposition uses Boolean tests $A_{ilu}=1\Longleftrightarrow X_i\in[l,u]$ and one inequality $\sum_{i=1}^n A_{ilu}\le u-l+1$. Enforcing domain consistency on each of these constraints to a common fixed point enforces range consistency of ALLDIFFERENT on the original variables. At a nonfailed fixed point, each remaining $v\in D_i$ extends to a tuple of pairwise different values with $X_i=v$ and $X_j\in[\min D_j,\max D_j]$ for $j\ne i$.

The propagation takes $O(nd^3)$ time in total down any one search branch, with domain-change wake-ups, constant cost per propagation of a membership test, and $O(n)$ total incremental propagation per capacity inequality on the branch.

## Depends on

- [The ALLDIFFERENT constraint](alldifferent-constraint.md): the conclusion concerns the original variables.
- [Interval-membership decomposition](interval-membership-decomposition.md): the local constraints being propagated.
- [Generalized arc consistency](../generalized-arc-consistency.md): the domain consistency enforced on each local constraint.
- [Bounds and range consistency](../bounds-and-range-consistency.md): the range consistency obtained on the original constraint.

## Proof depends on

- [Hall-interval exclusion](hall-interval-exclusion.md): identifies values that cannot support an outside variable.
- [Hall-interval support tests](hall-interval-support-tests.md): the completeness step from interval filtering to range supports.

## Expansion

In the proof of Theorem 1, Bessiere et al. take a Hall interval $[a,b]$. Its contained domains force their membership indicators to one. These already fill the capacity $b-a+1$, so the inequality forces every other indicator for $[a,b]$ to zero. Each corresponding membership constraint then removes the whole interval from its variable's domain. The authors count $O(nd^2)$ membership constraints with $O(d)$ wake-ups apiece, and $O(d^2)$ capacity constraints.

In their Examples 1–2, the five domains in order are $[3,4],[1,5],[3,4],[2,5],\{1\}$. The last variable fills $[1,1]$, so the second loses $1$. The first and third variables fill $[3,4]$, so the second and fourth both lose $3$ and $4$, leaving $\{2,5\}$ for each.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska, C.-G. Quimper and T. Walsh, [“Decompositions of All Different, Global Cardinality and Related Constraints”](https://www.ijcai.org/Proceedings/09/Papers/077.pdf), IJCAI 2009, §2 (domain and range consistency; branch costs) and §3, equations (1)–(2), Examples 1–2 and Theorem 1 with proof, p. 420. See also the [authors' preprint, version 1](https://arxiv.org/abs/0905.3755v1), §3.
