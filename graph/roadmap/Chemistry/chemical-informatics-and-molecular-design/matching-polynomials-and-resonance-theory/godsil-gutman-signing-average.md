# Godsil-Gutman Expected Characteristic Polynomial of Signings

Averaging the characteristic polynomials of all edge signings of a finite simple graph gives its matching polynomial: the matching polynomial is the expected characteristic polynomial of a uniformly random signed adjacency matrix.

Let $G=(V,E)$ be a finite simple graph (no loops, no multiple edges) with $n=|V|\ge 1$ vertices. For $k\ge 0$ let $m_k(G)$ be the number of matchings of $G$ with exactly $k$ edges, with $m_0(G)=1$ and $m_k(G)=0$ for $2k>n$. The matching polynomial of $G$ is

$$
\mu(G,x)=\sum_{k=0}^{\lfloor n/2\rfloor}(-1)^k m_k(G)\,x^{n-2k}.
$$

A signing of $G$ is a map $s:E\to\lbrace +1,-1\rbrace$. Its signed adjacency matrix $A_s$ is the real symmetric $n\times n$ matrix with $(A_s)_{uv}=(A_s)_{vu}=s(uv)$ whenever $uv\in E$ and all other entries (including the diagonal) equal to $0$. Write $\phi(A_s,x)=\det(xI-A_s)$ for its characteristic polynomial.

Theorem. The identity

$$
\frac{1}{2^{|E|}}\sum_{s:E\to\lbrace +1,-1\rbrace}\phi(A_s,x)=\mu(G,x)
$$

holds in $\mathbb{Q}[x]$; in particular the left side has integer coefficients. When $E=\emptyset$ both sides equal $x^n$. Equivalently, if $s$ is chosen uniformly at random from the $2^{|E|}$ signings, then $\mathbb{E}\,\phi(A_s,x)=\mu(G,x)$.

## Context

The matching polynomial is the acyclic (reference) polynomial of topological resonance energy and generates the Hosoya index, so this identity ties Kekule-type enumeration to spectral data of conjugated molecules. The same averaging identity is the starting point of the interlacing-polynomial construction of bipartite Ramanujan graphs.

## Depends on

None.

## Proof depends on

None.

## Expansion

Expand $\det(xI-A_s)$ by the Leibniz formula as a signed sum over permutations $\sigma$ of $V$; a term is nonzero only if every non-fixed point $u$ satisfies $u\sigma(u)\in E$, so the non-trivial cycles of $\sigma$ are transpositions along edges of $G$ or cycles of length at least $3$ along cycles of $G$. A transposition along $uv$ contributes $-(-s(uv))^2=-1$, independently of $s$, while each fixed point contributes $x$. A cycle of length at least $3$ uses each of its (distinct) graph edges exactly once, so the term carries a product $\prod_{e\in F}s(e)$ over a nonempty edge set $F$, and $\sum_s\prod_{e\in F}s(e)=0$. Hence only permutations made of fixed points and $k$ disjoint edge transpositions survive the average, each contributing $(-1)^k x^{n-2k}$, and they are in bijection with the $k$-matchings of $G$. Prerequisites are the Leibniz expansion over a finite vertex type, the classification of permutations supported on graph edges into matchings plus graph cycles, the vanishing of averages of nonempty products of independent signs, and a matchings-based definition of $\mu$ with its basic counting lemmas.

## Sources

- C. D. Godsil, I. Gutman, On the theory of the matching polynomial, Journal of Graph Theory 5 (1981) 137-144. [doi:10.1002/jgt.3190050203](https://doi.org/10.1002/jgt.3190050203)
