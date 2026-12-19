# Sen: properties alpha and beta characterize ordering rationalizability

Sen showed that the contraction property alpha and the expansion property beta together are exactly what a choice function needs to come from maximizing a complete and transitive preference.

**Setting.** Let $X$ be a finite nonempty set and $C$ a choice function assigning to each nonempty $S \subseteq X$ a nonempty $C(S) \subseteq S$. Consider:

- property $\alpha$: if $x \in S \subseteq T$ and $x \in C(T)$ then $x \in C(S)$;
- property $\beta$: if $x, y \in C(S)$ and $S \subseteq T$ then $x \in C(T)$ if and only if $y \in C(T)$;
- property $\gamma$: if $x \in C(S_j)$ for every $j$ in a nonempty finite family, then $x \in C(\bigcup_j S_j)$;
- WARP: if $S \subseteq T$ and $C(T) \cap S \ne \emptyset$ then $C(S) = C(T) \cap S$.

A relation $R$ on $X$ *rationalizes* $C$ if $C(S) = \{x \in S : xRy \text{ for all } y \in S\}$ for every nonempty $S$.

**Theorem (Sen 1971).** (i) $C$ satisfies $\alpha$ and $\beta$ if and only if it satisfies WARP, if and only if it is rationalized by a complete preorder. (ii) $C$ is rationalized by some binary relation if and only if it satisfies $\alpha$ and $\gamma$; the rationalizing relation can then be taken to be the base relation $xRy \iff x \in C(\{x,y\})$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Sen, A. K. (1971). Choice functions and revealed preference. Review of Economic Studies 38.](https://doi.org/10.2307/2296384)
