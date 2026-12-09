# PLS-reductions between local search problems

This page defines the notion of reduction used to compare problems in $\mathsf{PLS}$. Under such a reduction, finding local optima for one problem lets us find local optima for another.

Let $P$ and $Q$ be problems in $\mathsf{PLS}$. Each instance $x$ of such a problem comes with a set $F(x)$ of feasible solutions and a polynomial-time algorithm $C$. Given $s \in F(x)$, the algorithm $C$ outputs either "locally optimal" or a neighbour $s' \in F(x)$ with strictly better cost. A local optimum of $x$ is a locally optimal $s \in F(x)$, one on which $C$ reports no improvement.

**Definition.** A PLS-reduction from $P$ to $Q$ is a pair of polynomial-time maps $f$, $g$ such that $f$ maps instances of $P$ to instances of $Q$ and $g(x, \cdot)$ maps every local optimum of $f(x)$ to a local optimum of $x$.

## Depends on

- [The class PLS](the-class-pls.md)

## Proof depends on

None.

## Sources

- Original definition: D. S. Johnson, C. H. Papadimitriou and M. Yannakakis, "How easy is local search?", *Journal of Computer and System Sciences* 37(1):79–100, 1988. The formulation follows Roughgarden, Lecture 19, Section 2, which credits it to them.
- T. Roughgarden, *Stanford CS364A Algorithmic Game Theory*, Lecture 19, 2013, <https://theory.stanford.edu/~tim/f13/l/l19.pdf>, Section 2
