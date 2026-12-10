# The ε-CONSENSUS-HALVING search problem

This page defines ε-CONSENSUS-HALVING, an explicit search problem in which an interval is to be cut, and its pieces labelled into two groups, so that each of $n$ agents values the two groups almost equally. It is one of the explicit total search problems studied in TFNP.

**Definition.** For each agent $i\in[n]$, where $[n]=\{1,\dots,n\}$, a non-negative measure $\mu_i$ on an interval $A=[0,x]$ (with $x>0$ part of the input) integrating to $1$ is given as an explicit step function (endpoints and values of its constant pieces, in binary), together with $\varepsilon\ge0$ in binary. A solution is a set of $n$ cut points dividing $A$ into at most $n+1$ subintervals, each labelled $A_+$ or $A_-$, such that $|\mu_i(A_+)-\mu_i(A_-)|\le\varepsilon$ for every $i$. Here $A_+$ and $A_-$ also denote the union of the subintervals with that label, and $\mu_i(A_+)$, $\mu_i(A_-)$ are agent $i$'s values for those unions. Totality is the Hobby–Rice theorem (Simmons–Su).

## Depends on

- [The class TFNP](../../total-search-problems/tfnp.md)

## Proof depends on

None.

## Sources

- Aris Filos-Ratsikas and Paul W. Goldberg, "Consensus Halving is PPA-Complete", STOC (2018), arXiv:1711.04503. Definition of ε-Consensus-Halving (def:ch), with the remark after it that the proof of Simmons and Su gives containment in PPA.
