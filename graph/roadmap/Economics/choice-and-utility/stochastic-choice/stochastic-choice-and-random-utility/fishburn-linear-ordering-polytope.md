# Triangle inequalities and the linear ordering polytope

Binary choice probabilities come from random linear orders exactly when they lie in the linear ordering polytope; the triangle inequalities describe this polytope for up to five alternatives but not from six on.

**Setting.** $X$ is finite with $n=|X|\ge2$, and $p(x,y)\in[0,1]$, for distinct $x,y$, satisfy $p(x,y)+p(y,x)=1$. A strict linear order $\succ$ has incidence vector $\chi^\succ$ with $\chi^\succ_{xy}=1$ if $x\succ y$ and $0$ otherwise. The linear ordering polytope $P_{LO}^n$ is the convex hull of these vectors.

**Theorem (status reported by Fishburn 1992).** $p$ is induced by a probability $\mu$ on linear orders, $p(x,y)=\mu\{\succ:x\succ y\}$, if and only if $p\in P_{LO}^n$. Every induced $p$ satisfies the triangle inequalities

$$
p(x,y)+p(y,z)+p(z,x)\le2\qquad\text{for distinct }x,y,z .
$$

For $n\le5$ the triangle inequalities, with $0\le p\le1$ and complementarity, characterize induced probabilities; for every $n\ge6$ there are $p$ satisfying all of them that are not induced.

## Depends on

- [Random choice rule](random-choice-rule.md)

## Proof depends on

None.

## Expansion

- Induced probabilities are convex combinations of incidence vectors, giving the polytope characterization.
- Each linear order has at most two of the three relations of a 3-cycle, giving the triangle inequalities.
- For $n\le5$ the facets of $P_{LO}^n$ are trivial or triangle facets (verified by complete facet enumeration).
- For $n=6$ a non-triangle facet (for example a Möbius ladder facet) gives a violating point, which lifts to all $n\ge6$.

## Sources

- [Induced binary probabilities and the linear ordering polytope: a status report](https://doi.org/10.1016/0165-4896(92)90038-7) — Fishburn, P. C. (1992), Mathematical Social Sciences 23, 67–80.
