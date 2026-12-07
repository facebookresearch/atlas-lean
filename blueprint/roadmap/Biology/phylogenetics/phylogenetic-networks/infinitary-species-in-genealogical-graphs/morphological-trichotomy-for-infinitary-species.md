# Morphological trichotomy for infinitary species

An infinitary species in the genealogical graph of all individuals that ever live is defined by ancestry alone. This page asks how a property of individuals, such as a morphological trait, can be distributed over the members of such a species.

Let $G = (V,E)$ be the genealogical graph of all individuals that ever live, with a directed edge from each parent to each child. An ancestor of an individual $v$ is an individual $u$ from which a directed path of one or more edges leads to $v$. Then $v$ is a descendant of $u$. Assume:

- (A1) $G$ has only finitely many roots (parentless individuals);
- (A2) no individual has infinitely many children;
- (A3) each $v \in V$ has a birthdate $t(v) \in \mathbb{R}$ with $t(u) < t(v)$ whenever $u$ is a parent of $v$, and for every $x \in \mathbb{R}$ only finitely many individuals are born before $x$;
- (A4) $G$ is infinite.

A property $P$ of individuals is any property that each individual either satisfies or fails. Two infinite sets are **almost equal** if their symmetric difference is finite. A statement holds for almost every member of an infinite set $C$ if the members for which it holds form a set almost equal to $C$, that is, it fails for only finitely many members. An **infinitary genus** is an infinite set of individuals closed under ancestry, that is, a set that contains every ancestor of each of its members. An **infinitary species** (inspecies) is an infinitary genus containing no strictly smaller infinitary genus.

**Proposition.** (Morphological trichotomy.) Under (A1)–(A4), the following holds. For any property $P$ of individuals and inspecies $C$, exactly one holds: $P$ holds for almost every member of $C$; $P$ fails for almost every member of $C$; or every member of $C$ has both a descendant in $C$ satisfying $P$ and a descendant in $C$ failing $P$.

## Expansion

The trichotomy follows by applying the minimality argument for descendants in infinite subsets to the sets where $P$ holds or fails.

## Sources

- Samuel Alexander, "Infinite graphs in systematic biology, with an application to the species problem", arXiv (2012); Acta Biotheoretica (2013). Proposition 7. <https://doi.org/10.48550/arXiv.1201.2869>. Published version: Acta Biotheoretica 61(2) (2013), 181–201, <https://doi.org/10.1007/s10441-012-9168-y>; the locator above refers to the arXiv version.
