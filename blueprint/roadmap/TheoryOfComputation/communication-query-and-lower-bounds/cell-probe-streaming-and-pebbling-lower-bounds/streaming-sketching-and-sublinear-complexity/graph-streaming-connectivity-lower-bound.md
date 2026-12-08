# Single-pass graph streaming space lower bound for $s$-$t$ connectivity

Deciding $s$-$t$ connectivity of an $n$-vertex graph in a single insertion-only edge stream requires $\Omega(n)$ bits of space, by a reduction from Indexing.

## Statement

Let $n \ge 4$ be an integer and consider insertion-only streams of undirected edges on vertex set $V = \{1, \dots, n\}$. For every error bound $0 \le \varepsilon < 1/2$, any single-pass randomized streaming algorithm deciding $s$-$t$ connectivity on $n$-vertex graphs with error at most $\varepsilon$ requires $\Omega(n)$ bits of space.

## Proof

For the lower bound, reduce from $\mathrm{INDEX}_k$ with $k = \lfloor (n - 2)/2 \rfloor$: given $x \in \{0,1\}^k$, Alice creates vertices $u_1, \dots, u_k$ and $v_1, \dots, v_k$ and inserts edge $(u_j, v_j)$ iff $x_j = 1$, sending the streaming memory state to Bob. Given index $i \in \{1, \dots, k\}$, Bob inserts edges $(s, u_i)$ and $(v_i, t)$. Then $s$ and $t$ are connected if and only if $x_i = 1$. Thus the streaming space $S$ satisfies

$$
S \ge R_{\varepsilon}^{\to}(\mathrm{INDEX}_k) \ge (1 - H_2(\varepsilon)) k = \Omega(n).
$$

## Depends on

- [Semi-streaming graph model with insertion-only, dynamic and random-order edge streams](../../../../ComputerScience/algorithmic-models-and-classical-problems/streaming-sketching-and-sublinear-algorithms/sketching-streaming-and-sublinear-algorithms/semi-streaming-matching-and-vertex-cover/semi-streaming-graph-model.md)
- [Randomized streaming algorithm with $s$ bits of memory](../../../../ComputerScience/algorithmic-models-and-classical-problems/streaming-sketching-and-sublinear-algorithms/frequency-moments-of-data-streams/streaming-algorithm.md)

## Proof depends on

- [One-way randomized lower bound for the Indexing problem](index-problem-one-way-lower-bound.md)
- [Randomized streaming algorithm with $s$ bits of memory](../../../../ComputerScience/algorithmic-models-and-classical-problems/streaming-sketching-and-sublinear-algorithms/frequency-moments-of-data-streams/streaming-algorithm.md)

## Sources

- M. R. Henzinger, P. Raghavan, and S. Rajagopalan, "Computing on data streams", *External Memory Algorithms*, DIMACS Series 50, pp. 107–118, 1999, [https://doi.org/10.1090/dimacs/050/05](https://doi.org/10.1090/dimacs/050/05).
