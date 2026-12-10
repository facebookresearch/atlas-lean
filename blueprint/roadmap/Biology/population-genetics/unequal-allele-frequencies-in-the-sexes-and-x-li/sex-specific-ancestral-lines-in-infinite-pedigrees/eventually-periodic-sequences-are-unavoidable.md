# Eventually periodic sequences are unavoidable

This page asks which infinite sequences of parent genders must occur along some descending line in every infinite pedigree with finitely many founders. It answers the question for sequences that repeat with a fixed period from some point on.

An **infinite $n$-gendered population** (pedigree) is a directed graph $G = (V,E)$, with an edge $(v,u)$ meaning "$v$ is a parent of $u$", together with birthdates $t : V \to \mathbb R$ and edge genders $g : E \to \{1,\dots,n\}$, such that:

1. there are finitely many parentless vertices (roots);
2. each vertex has finitely many children;
3. for each $r \in \mathbb R$ only finitely many vertices have $t(v) \le r$, and $t(u) < t(v)$ for every edge $(u,v)$;
4. $|V| = \infty$;
5. every non-root $u$ has, for each $i \in \{1,\dots,n\}$, a parent $v$ with $g(v,u) = i$.

(For $n = 2$: every individual other than the founders has a mother and a father.) A sequence $s = (s_1, s_2, \dots) \in \{1,\dots,n\}^{\mathbb N}$ is **realized** in $G$ if there is an infinite descending line $v_1, v_2, \dots$ with $v_i$ a parent of $v_{i+1}$ and $g(v_i,v_{i+1}) = s_i$. It is **biologically unavoidable** if every infinite $n$-gendered population realizes it.

A sequence $s$ is **periodic** with period $p \ge 1$ if $s_{i+p} = s_i$ for all $i$. It is **eventually periodic** if, for some $k \ge 0$, the tail $(s_{k+1}, s_{k+2}, \dots)$ is periodic, that is, $s$ is a finite sequence of length $k$ followed by a periodic sequence.

**Theorem.** Every eventually periodic sequence is biologically unavoidable.

For $n = 1$ the theorem is König's lemma: a finitely branching infinite tree with finitely many roots has an infinite path. For instance, every infinite pedigree with finitely many founders contains an infinite purely paternal line, an infinite purely maternal line and an infinite line alternating father, mother, father, ...

## Depends on

- [Eventually periodic sequences](../../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-eventually-periodic.md)

## Proof depends on

None.

## Expansion

Let $V_i$ be the vertices reachable from a root by a path of length at most $i$; each $V_i$ is finite. For a sequence $s$ of period $p$ and a vertex $u \notin V_{p-1}$, walk backwards from $u$ choosing at each step the parent of the gender dictated by $s$ (read in reverse), stopping on entering $V_{p-1}$; this gives a finite path $s^*u$ ending at $u$ whose gender labels follow $s$ from a vertex of $V_{p-1}$. Infinitely many such paths start in the finite set $V_{p-1}$ and, by periodicity, can be aligned so that a König-type compactness argument extracts an infinite descending line realizing $s$. An eventually periodic sequence is handled by first following its finite prefix from a vertex that has infinitely many descendants realizing the periodic tail.

## Sources

- Samuel Alexander, "Biologically Unavoidable Sequences", *Electronic Journal of Combinatorics* 20 (2013), P31, <https://doi.org/10.37236/3035>; preprint arXiv:1212.0186, <https://doi.org/10.48550/arXiv.1212.0186>. Numbering of the arXiv version: Section 2, Theorem 6.
