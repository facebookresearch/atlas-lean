# Common core for eventually periodic lines

This page asks where, inside an infinite pedigree, the descending lines that realize eventually periodic gender sequences can be placed. In particular, it asks whether one ancestrally closed set of individuals can carry such a line for every eventually periodic sequence, with each line reaching below every member of the set.

An **infinite $n$-gendered population** (pedigree) is a directed graph $G = (V,E)$, with an edge $(v,u)$ meaning "$v$ is a parent of $u$", together with birthdates $t : V \to \mathbb R$ and edge genders $g : E \to \{1,\dots,n\}$, such that:

1. there are finitely many parentless vertices (roots);
2. each vertex has finitely many children;
3. for each $r \in \mathbb R$ only finitely many vertices have $t(v) \le r$, and $t(u) < t(v)$ for every edge $(u,v)$;
4. $|V| = \infty$;
5. every non-root $u$ has, for each $i \in \{1,\dots,n\}$, a parent $v$ with $g(v,u) = i$.

A sequence $s = (s_1, s_2, \dots) \in \{1,\dots,n\}^{\mathbb N}$ is **realized** in $G$ if there is an infinite descending line $v_1, v_2, \dots$ with $v_i$ a parent of $v_{i+1}$ and $g(v_i,v_{i+1}) = s_i$. Such a line **lies in** a set $V_0 \subseteq V$ if all its vertices $v_i$ belong to $V_0$.

A sequence $s$ is **eventually periodic** if, for some $k \ge 0$ and $p \ge 1$, $s_{i+p} = s_i$ for all $i > k$.

A vertex $u$ is an **ancestor** of $v$, and $v$ is a **descendant** of $u$, if there is a directed path of positive length from $u$ to $v$. A vertex has a descendant **along** a line if some vertex of the line is its descendant. A set $V_0 \subseteq V$ is **ancestrally closed** if, whenever $v \in V_0$ and $u$ is an ancestor of $v$, then $u \in V_0$.

**Theorem.** In every infinite $n$-gendered population $G = (V,E)$ there is an ancestrally closed set $V_0 \subseteq V$ such that every eventually periodic $s$ is realized by a line lying in $V_0$ along which every vertex of $V_0$ has a descendant.

## Depends on

- [Eventually periodic sequences](../../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-eventually-periodic.md)

## Proof depends on

- [Eventually periodic sequences are unavoidable](eventually-periodic-sequences-are-unavoidable.md)

## Sources

- Samuel Alexander, "Biologically Unavoidable Sequences", *Electronic Journal of Combinatorics* 20 (2013), P31, <https://doi.org/10.37236/3035>; preprint arXiv:1212.0186, <https://doi.org/10.48550/arXiv.1212.0186>. Numbering of the arXiv version: Section 2, Corollary 7.
