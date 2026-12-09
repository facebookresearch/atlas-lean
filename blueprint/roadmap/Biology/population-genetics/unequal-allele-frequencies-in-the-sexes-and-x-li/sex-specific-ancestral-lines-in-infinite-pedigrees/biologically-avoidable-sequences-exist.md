# Biologically avoidable sequences exist

This page asks whether every infinite sequence of fathers and mothers must occur along some descending line in every infinite pedigree. The alternative is that some two-gender sequence can be kept out of a suitably built infinite pedigree.

An **infinite $n$-gendered population** (pedigree) is a directed graph $G = (V,E)$, with an edge $(v,u)$ meaning "$v$ is a parent of $u$", together with birthdates $t : V \to \mathbb R$ and edge genders $g : E \to \{1,\dots,n\}$, such that:

1. there are finitely many parentless vertices (roots);
2. each vertex has finitely many children;
3. for each $r \in \mathbb R$ only finitely many vertices have $t(v) \le r$, and $t(u) < t(v)$ for every edge $(u,v)$;
4. $|V| = \infty$;
5. every non-root $u$ has, for each $i \in \{1,\dots,n\}$, a parent $v$ with $g(v,u) = i$.

(For $n = 2$: every individual other than the founders has a mother and a father.) A sequence $s = (s_1, s_2, \dots) \in \{1,\dots,n\}^{\mathbb N}$ is **realized** in $G$ if there is an infinite descending line $v_1, v_2, \dots$ with $v_i$ a parent of $v_{i+1}$ and $g(v_i,v_{i+1}) = s_i$. It is **biologically unavoidable** if every infinite $n$-gendered population realizes it, and **biologically avoidable** if it is not biologically unavoidable.

For $n = 2$, write the two genders as $M$ (male) and $F$ (female), so $\{M,F\} = \{1,2\}$ and $\{M,F\}^{\mathbb N}$ is the set of infinite sequences of sexes.

**Theorem (avoidable sequences exist).** There is a sequence $s \in \{M,F\}^{\mathbb N}$ that is biologically avoidable.

## Depends on

None.

## Proof depends on

None.

## Expansion

Avoidable sequences are built against the explicit populations $T_h$ with $h(n)$ males and $h(n)$ females in generation $n$: when $h \to \infty$, long blocks $M^e F$ with suitably chosen $e$ cannot be realized at any fixed height.

## Sources

- Samuel Alexander, "Biologically Unavoidable Sequences", *Electronic Journal of Combinatorics* 20 (2013), P31, <https://doi.org/10.37236/3035>; preprint arXiv:1212.0186, <https://doi.org/10.48550/arXiv.1212.0186>. Numbering of the arXiv version: Section 3, Corollary 12.
