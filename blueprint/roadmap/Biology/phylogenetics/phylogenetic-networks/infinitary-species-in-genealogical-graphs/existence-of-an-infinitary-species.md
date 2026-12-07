# Existence of an infinitary species

This page asks whether the genealogical graph of all individuals that ever live must contain an infinitary species, under four assumptions on roots, offspring numbers, birthdates and size. An infinitary species is a smallest infinite set of individuals closed under ancestry.

Let $G = (V,E)$ be the genealogical graph of all individuals that ever live, with a directed edge from each parent to each child. An ancestor of an individual $v$ is an individual $u$ from which a directed path of one or more edges leads to $v$. Then $v$ is a descendant of $u$. Assume:

- (A1) $G$ has only finitely many roots (parentless individuals);
- (A2) no individual has infinitely many children;
- (A3) each $v \in V$ has a birthdate $t(v) \in \mathbb{R}$ with $t(u) < t(v)$ whenever $u$ is a parent of $v$, and for every $x \in \mathbb{R}$ only finitely many individuals are born before $x$;
- (A4) $G$ is infinite.

An **infinitary genus** is an infinite set of individuals closed under ancestry, that is, a set that contains every ancestor of each of its members. An **infinitary species** (inspecies) is an infinitary genus containing no strictly smaller infinitary genus.

**Theorem.** Under (A1)–(A4), the following holds. At least one inspecies exists.

## Expansion

Existence uses König's lemma and Zorn's lemma: by (A1)–(A3) the set of infinitary genera is nonempty (the whole of $V$ is one), and the intersection of a decreasing chain of infinitary genera is again infinite and ancestrally closed, because finitely many roots, finite offspring numbers and the birthdate condition make the relevant ancestry trees locally finite; a minimal element is an inspecies.

## Sources

- Samuel Alexander, "Infinite graphs in systematic biology, with an application to the species problem", arXiv (2012); Acta Biotheoretica (2013). Theorem 3. <https://doi.org/10.48550/arXiv.1201.2869>. Published version: Acta Biotheoretica 61(2) (2013), 181–201, <https://doi.org/10.1007/s10441-012-9168-y>; the locator above refers to the arXiv version.
