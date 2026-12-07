# Dual Knight–Darwin law

The graph-theoretic Knight–Darwin law forbids perpetual self-fertilization in the genealogical graph of all individuals that ever live. This page asks what that law implies about branching and interbreeding inside infinitary species.

Let $G = (V,E)$ be the genealogical graph of all individuals that ever live, with a directed edge from each parent to each child. An ancestor of an individual $v$ is an individual $u$ from which a directed path of one or more edges leads to $v$. Then $v$ is a descendant of $u$. An infinite (directed) path is a sequence $v_1, v_2, \dots$ of individuals in which each $v_i$ is a parent of $v_{i+1}$. Two individuals breed together if both are parents of one individual. Assume:

- (A1) $G$ has only finitely many roots (parentless individuals);
- (A2) no individual has infinitely many children;
- (A3) each $v \in V$ has a birthdate $t(v) \in \mathbb{R}$ with $t(u) < t(v)$ whenever $u$ is a parent of $v$, and for every $x \in \mathbb{R}$ only finitely many individuals are born before $x$;
- (A4) $G$ is infinite.

An **infinitary genus** is an infinite set of individuals closed under ancestry, that is, a set that contains every ancestor of each of its members. An **infinitary species** (inspecies) is an infinitary genus containing no strictly smaller infinitary genus.

**Theorem.** (Dual Knight–Darwin law.) Assume (A1)–(A4). If moreover $G$ has no infinite directed path of individuals each with fewer than $2$ parents (the graph-theoretic Knight–Darwin law: no perpetual self-fertilization), then no inspecies contains an infinite path of individuals each with fewer than $2$ children; infinitely many individuals have several children; and within an inspecies every individual has a pair of descendants that breed together.

## Expansion

The dual law follows by applying minimality to the ancestral closure of an infinite path of single-child individuals.

## Sources

- Samuel Alexander, "Infinite graphs in systematic biology, with an application to the species problem", arXiv (2012); Acta Biotheoretica (2013). Theorem 9. <https://doi.org/10.48550/arXiv.1201.2869>. Published version: Acta Biotheoretica 61(2) (2013), 181–201, <https://doi.org/10.1007/s10441-012-9168-y>; the locator above refers to the arXiv version.
