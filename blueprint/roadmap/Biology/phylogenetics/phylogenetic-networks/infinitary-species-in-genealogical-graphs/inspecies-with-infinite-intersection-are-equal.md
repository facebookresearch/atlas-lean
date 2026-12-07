# Inspecies with infinite intersection are equal

This page asks how two infinitary species in the genealogical graph of all individuals that ever live can overlap. It considers what follows when the two species share infinitely many members.

Let $G = (V,E)$ be the genealogical graph of all individuals that ever live, with a directed edge from each parent to each child. An ancestor of an individual $v$ is an individual $u$ from which a directed path of one or more edges leads to $v$. Then $v$ is a descendant of $u$. Assume:

- (A1) $G$ has only finitely many roots (parentless individuals);
- (A2) no individual has infinitely many children;
- (A3) each $v \in V$ has a birthdate $t(v) \in \mathbb{R}$ with $t(u) < t(v)$ whenever $u$ is a parent of $v$, and for every $x \in \mathbb{R}$ only finitely many individuals are born before $x$;
- (A4) $G$ is infinite.

An **infinitary genus** is an infinite set of individuals closed under ancestry, that is, a set that contains every ancestor of each of its members. An **infinitary species** (inspecies) is an infinitary genus containing no strictly smaller infinitary genus. Two inspecies have infinite intersection if infinitely many individuals belong to both of them.

**Proposition.** Under (A1)–(A4), the following holds. Two inspecies with infinite intersection are equal.

## Expansion

The intersection property follows from the same minimality argument as the property that every member of an inspecies has a descendant in every infinite subset of it.

## Sources

- Samuel Alexander, "Infinite graphs in systematic biology, with an application to the species problem", arXiv (2012); Acta Biotheoretica (2013). Proposition 8. <https://doi.org/10.48550/arXiv.1201.2869>. Published version: Acta Biotheoretica 61(2) (2013), 181–201, <https://doi.org/10.1007/s10441-012-9168-y>; the locator above refers to the arXiv version.
