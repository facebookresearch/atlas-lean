# PLS is contained in TFNP

This page asks whether every instance of a polynomial local search problem has a solution. It also asks where the class $\mathsf{PLS}$ sits relative to $\mathsf{TFNP}$, the class of total search problems whose solutions can be checked efficiently.

A problem in $\mathsf{PLS}$ is given by a polynomial $p$, a polynomial-time recognizable set of instances, for each instance $x$ a set $F(x) \subseteq \{0,1\}^{\le p(|x|)}$ of feasible solutions with polynomial-time membership, and three polynomial-time algorithms: $A$ outputs some $s_0 \in F(x)$; $B$ computes an integer cost $c(x, s)$ for $s \in F(x)$; and $C$, given $s \in F(x)$, outputs either "locally optimal" or a neighbour $s' \in F(x)$ with strictly better cost. Here $|x|$ is the length of the instance $x$, and $\{0,1\}^{\le p(|x|)}$ is the set of binary strings of length at most $p(|x|)$. The task is to find a locally optimal $s \in F(x)$, one on which $C$ reports no improvement.

A search problem is total when every instance has at least one solution. $\mathsf{TFNP}$ is the class of total search problems whose solutions have length polynomial in the instance and can be verified in polynomial time.

**Theorem.** Every $\mathsf{PLS}$ problem is total, since iterating $C$ from $A(x)$ strictly improves the cost over a finite set, so $\mathsf{PLS} \subseteq \mathsf{TFNP}$.

## Depends on

- [The class TFNP](tfnp.md)
- [The class PLS](the-class-pls.md)

## Proof depends on

None.

## Sources

- T. Roughgarden, *Stanford CS364A Algorithmic Game Theory*, Lecture 19, 2013, <https://theory.stanford.edu/~tim/f13/l/l19.pdf>, Section 2
