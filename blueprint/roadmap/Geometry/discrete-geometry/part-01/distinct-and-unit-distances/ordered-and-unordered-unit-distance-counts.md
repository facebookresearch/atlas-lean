# Ordered and unordered unit-distance counts

Let $P$ be a finite subset of the Euclidean plane and let $u(P)$ be its number of unordered unit-distance pairs. Then

$$
\#\{(p,q)\in P\times P : \operatorname{dist}(p,q)=1\}=2u(P).
$$

## Depends on

- [Number of unit distances](unit-dist-num.md)

## Remarks

**The sources' versions.** Diestel states the degree-sum identity for graphs: "if we sum up all the vertex degrees in $G$, we count every edge exactly twice: once from each of its ends. Thus $|E| = \frac{1}{2}\sum_{v\in V} d(v) = \frac{1}{2}\, d(G)\cdot|V|$" (Section 1.2, p. 5). Erdős counts how often a distance occurs among the pairs of $n$ points: "Denoting by $g(n;r)$ the maximum number of times a given distance $r$ can occur among $n$ points of a plane" (Section 3, p. 248), and in the proof of his Theorem 2 he writes: "Assuming that there are $x_i$ points at distance $r$ from $P_i$, clearly $g(n;r)=\max\frac{1}{2}\sum_{i=1}^n x_i$" (proof of Theorem 2, p. 249). Erdős states it for a given distance $r$, inside the maximum over the sets of $n$ points of the plane; the statement above states it for the distance $1$ and each finite set $P$.

## Sources

- R. Diestel, *Graph Theory*, sixth edition, Springer, 2025, Section 1.2, p. 5, the paragraph before Proposition 1.2.1, read in the author's free preview of Chapter 1, <https://diestel-graph-theory.com/basic.html>.
- P. Erdős, "On sets of distances of $n$ points", *The American Mathematical Monthly* 53 (1946), 248–250, Section 3, pp. 248–249 (the proof of Theorem 2 on p. 249), <https://users.renyi.hu/~p_erdos/1946-03.pdf>.
