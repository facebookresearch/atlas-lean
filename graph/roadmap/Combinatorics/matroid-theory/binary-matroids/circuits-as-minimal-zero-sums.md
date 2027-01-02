# Circuits as minimal zero sums

Let $M$ be a matroid with finite ground set $E$. Let $(v_e)_{e\in E}$ be a
representation of $M$ in a vector space over the two-element field $\mathbb F_2$:
a subset of $E$ is independent in $M$ exactly when its indexed vectors are linearly independent.

A subset $S\subseteq E$ is a circuit of $M$ if and only if it is nonempty and

$$
\sum_{e\in S}v_e=0,\qquad
\sum_{e\in T}v_e\ne 0\quad\text{for every }\varnothing\ne T\subsetneq S.
$$

For a singleton $S$ the condition on proper subsets is vacuous.

## Sources

- J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, chapter 6 on binary matroids (not read; unverified).
