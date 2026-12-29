# The cycle space as a kernel

Let $M$ be a matroid with finite ground set $E$. Let $(v_e)_{e\in E}$ represent $M$
in a vector space $V$ over the two-element field $\mathbb F_2$: independence in $M$
agrees with linear independence of the corresponding indexed vectors. Define the column map
and the support of a vector $x$ by

$$
A:\mathbb F_2^E\longrightarrow V,\qquad A(x)=\sum_{e\in E}x_e v_e,\qquad
S(x)=\{e\in E:x_e\ne 0\}.
$$

For every $x\in\mathbb F_2^E$, membership in $\ker A$ is equivalent to $S(x)$ being
a union of a finite list of pairwise disjoint circuits of $M$. The empty list gives
the empty support of the zero vector. The cycle space, consisting of the indicators
of these unions, is the subspace $\ker A$.

For all $x,y\in\mathbb F_2^E$, the support $S(x+y)$ is the symmetric difference
of $S(x)$ and $S(y)$.

## Sources

- J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, chapter 6 on binary matroids (not read; unverified).
