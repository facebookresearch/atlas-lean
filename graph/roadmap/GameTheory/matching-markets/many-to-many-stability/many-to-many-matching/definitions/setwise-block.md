# Setwise block of a many-to-many matching

Let $\mu$ be a [matching](matching.md) in a [many-to-many market](market.md) with workers $W$ and firms $F$. Take finite $W'\subseteq W$ and $F'\subseteq F$ with $C=W'\cup F'\ne\emptyset$, and a matching $\mu'$. The triple $\langle W',F',\mu'\rangle$ is a *setwise block* of $\mu$ if every $s\in C$ satisfies all three conditions:

- $\mu'(s)\setminus\mu(s)\subseteq C$: only new partners must belong to the coalition.
- Agent $s$ strictly prefers $\mu'(s)$ to $\mu(s)$.
- Agent $s$ [chooses](choice.md) all of $\mu'(s)$ under its ranking $P(s)$, that is, $\mathrm{Ch}(\mu'(s),P(s))=\mu'(s)$.

## Sources

- Source: F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*, Theoretical Economics 1(2) (2006), 233–273 (Definition 4.1, finite markets) (not read; unverified)
