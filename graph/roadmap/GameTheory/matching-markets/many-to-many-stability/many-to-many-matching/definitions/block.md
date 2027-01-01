# Coalitional block of a many-to-many matching

Let $\mu$ be a [matching](matching.md) in a [many-to-many market](market.md) with workers $W$ and firms $F$. For finite $W'\subseteq W$, $F'\subseteq F$ and another matching $\mu'$, the triple $\langle W',F',\mu'\rangle$ is a *block* of $\mu$ if the following hold for $C=W'\cup F'$:

- $C$ is nonempty; either side alone may be empty.
- For every $s\in C$, all partners in $\mu'(s)$ belong to $C$, and $s$ weakly prefers $\mu'(s)$ to $\mu(s)$: the sets are equal or $s$ strictly prefers the former.
- At least one $s\in C$ strictly prefers $\mu'(s)$ to $\mu(s)$.

## Sources

- Source: F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*, Theoretical Economics 1(2) (2006), 233–273 (Definition 3.2, finite markets) (not read; unverified)
