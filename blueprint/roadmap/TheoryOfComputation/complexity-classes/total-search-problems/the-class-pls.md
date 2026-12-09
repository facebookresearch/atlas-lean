# The class PLS

This page defines the complexity class $\mathsf{PLS}$ of polynomial local search problems. These are search problems that ask for a solution which a polynomial-time improvement procedure cannot improve with respect to an integer cost.

**Definition.** A problem in $\mathsf{PLS}$ is given by a polynomial $p$, a polynomial-time recognizable set of instances, for each instance $x$ a set $F(x) \subseteq \{0,1\}^{\le p(|x|)}$ of feasible solutions with polynomial-time membership, and three polynomial-time algorithms: $A$ outputs some $s_0 \in F(x)$; $B$ computes an integer cost $c(x, s)$ for $s \in F(x)$; and $C$, given $s \in F(x)$, outputs either "locally optimal" or a neighbour $s' \in F(x)$ with strictly better cost. The task is to find a locally optimal $s \in F(x)$, one on which $C$ reports no improvement.

Here $|x|$ is the length of the instance $x$, and $\{0,1\}^{\le p(|x|)}$ is the set of binary strings of length at most $p(|x|)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Original definition: D. S. Johnson, C. H. Papadimitriou and M. Yannakakis, "How easy is local search?", *Journal of Computer and System Sciences* 37(1):79–100, 1988. The formulation follows Roughgarden, Lecture 19, Section 2, which credits it to them.
- T. Roughgarden, *Stanford CS364A Algorithmic Game Theory*, Lecture 19, 2013, <https://theory.stanford.edu/~tim/f13/l/l19.pdf>, Section 2
