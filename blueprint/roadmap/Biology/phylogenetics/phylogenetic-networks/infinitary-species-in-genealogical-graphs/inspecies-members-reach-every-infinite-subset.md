# Inspecies members reach every infinite subset

This page concerns the internal structure of an infinitary species in the genealogical graph of all individuals that ever live. It describes how the members of the species relate by descent to its infinite subsets and to its other members.

Let $G = (V,E)$ be the genealogical graph of all individuals that ever live, with a directed edge from each parent to each child. An ancestor of an individual $v$ is an individual $u$ from which a directed path of one or more edges leads to $v$. Then $v$ is a descendant of $u$. Assume:

- (A1) $G$ has only finitely many roots (parentless individuals);
- (A2) no individual has infinitely many children;
- (A3) each $v \in V$ has a birthdate $t(v) \in \mathbb{R}$ with $t(u) < t(v)$ whenever $u$ is a parent of $v$, and for every $x \in \mathbb{R}$ only finitely many individuals are born before $x$;
- (A4) $G$ is infinite.

Two infinite sets are **almost equal** if their symmetric difference is finite. A statement holds for almost every member of an infinite set $C$ if the members for which it holds form a set almost equal to $C$, that is, it fails for only finitely many members. An **infinitary genus** is an infinite set of individuals closed under ancestry, that is, a set that contains every ancestor of each of its members. An **infinitary species** (inspecies) is an infinitary genus containing no strictly smaller infinitary genus.

**Proposition.** Under (A1)–(A4), the following holds. If $C$ is an inspecies, every individual of $C$ has a descendant in every infinite subset of $C$; in particular every individual of $C$ is an ancestor of almost every member of $C$.

## Expansion

Minimality forces this property: if some member had no descendant in an infinite subset $S$, the ancestral closure of $S$ would be a strictly smaller infinitary genus.

## Sources

- Samuel Alexander, "Infinite graphs in systematic biology, with an application to the species problem", arXiv (2012); Acta Biotheoretica (2013). Propositions 5 and 6. <https://doi.org/10.48550/arXiv.1201.2869>. Published version: Acta Biotheoretica 61(2) (2013), 181–201, <https://doi.org/10.1007/s10441-012-9168-y>; the locators above refer to the arXiv version.
