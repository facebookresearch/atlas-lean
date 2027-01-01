# Duals and minors of finite binary matroids

Let $M$ be a matroid whose ground set $E$ is a finite subset of an ambient set $A$.
Call a matroid binary if its ground elements index vectors over the two-element
field $\mathbb F_2$ such that independence in the matroid agrees with linear
independence of the corresponding indexed vectors.

If $M$ is binary, then the following matroids are binary:

- the dual $M^*$;
- the deletion $M\setminus X$ and the contraction $M/X$ for every $X\subseteq A$;
- every minor $N$ of $M$ on the same ambient set, that is, every matroid of the form
  $(M/C)\setminus D$ with $C,D\subseteq A$.

The sets of elements deleted or contracted may be empty and need not be contained
in $E$. The two sets $C$ and $D$ need not be disjoint.

## Sources

- J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, chapter 6 on binary matroids (not read; unverified).
