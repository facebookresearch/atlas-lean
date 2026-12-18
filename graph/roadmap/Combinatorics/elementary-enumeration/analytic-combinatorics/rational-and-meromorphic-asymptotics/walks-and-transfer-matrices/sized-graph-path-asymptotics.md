# Path asymptotics in an irreducible aperiodic sized graph

Let $\Gamma$ be a sized graph with positive edge weights that is [irreducible and aperiodic](irreducible-aperiodic-sized-graph.md), let $T(z)$ be its [transfer matrix](transfer-matrix-of-a-sized-graph.md), and let $F_{ij}(z)=[(I-T(z))^{-1}]_{ij}$ be the series of its [walks from $i$ to $j$ by total size](sized-walk-resolvent.md).

**Theorem.** There are a constant $\lambda_1>0$, numbers $\phi_{ij}$ and a number $\varpi$ with $0\le\varpi<\lambda_1$ such that, for all vertices $i,j$ of $\Gamma$,

$$
[z^n]F_{ij}(z)=\phi_{ij}\lambda_1^n+O(\varpi^n)\qquad(n\longrightarrow\infty).
$$

## Depends on

- [Transfer matrices of sized graphs](transfer-matrix-of-a-sized-graph.md)
- [Irreducible and aperiodic sized graphs](irreducible-aperiodic-sized-graph.md)
- [Walk generating functions by total size](sized-walk-resolvent.md)

## Proof depends on

- [Dominant pole of the walk series of an irreducible matrix](dominant-pole-of-walk-series.md)

## Proof outline

Walks of total size $n$ from $i$ to $j$ in $\Gamma$ correspond to walks of length $n$ between the same vertices of the relay graph, so the quasi-inverse of the relay graph's matrix describes the walks of $\Gamma$ with size taken into account. The source then transcribes the theorem on walks in an irreducible aperiodic graph to $\Gamma$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009: §V.6.2, the relay construction and Corollary V.1(i), (109), printed pp. 357–358; Theorem V.7, printed p. 343. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
