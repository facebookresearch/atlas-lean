# Circuit tests for binarity

Let $M$ be a matroid with finite ground set $E$. A circuit is a minimal dependent
set. A cocircuit of $M$ is a circuit of its dual $M^*$. The following conditions
are equivalent:

1. $M$ is binary: there are vectors $(v_e)_{e\in E}$ in a vector space over the
   two-element field $\mathbb F_2$ such that a subset of $E$ is independent in $M$
   exactly when its indexed vectors are linearly independent.
2. For every circuit $C$ and every cocircuit $D$ of $M$, the number $|C\cap D|$ is even.
3. For every two distinct circuits $C$ and $T$ of $M$, their symmetric difference
   $(C\setminus T)\cup(T\setminus C)$ is the union of a finite list of pairwise
   disjoint circuits of $M$.

The ground set may be empty. The third condition imposes no restriction when there
are fewer than two circuits.

## Sources

- J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, chapter 6 on binary matroids (not read; unverified).
