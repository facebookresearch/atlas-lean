# Undirected configuration model

Given $n \ge 1$ vertices and nonnegative integer degrees $\mathbf{d} = (d_1, \dots, d_n)$ with even total degree $L_n = \sum_{i=1}^n d_i = 2m$, the **undirected configuration model** $\mathrm{CM}_n(\mathbf{d})$ is the random multigraph obtained by attaching $d_i$ labeled half-edges to vertex $i$ and choosing a uniformly random perfect matching of all $2m$ half-edges.

## Definition

Let $n \ge 1$ and $\mathbf{d} = (d_1, \dots, d_n) \in \mathbb{Z}_{\ge 0}^n$ satisfy $L_n = \sum_{i=1}^n d_i = 2m$ for some integer $m \ge 0$. Form the disjoint set of $2m$ labeled half-edges (stubs)

$$
H(\mathbf{d}) = \bigl\{(i, r) : 1 \le i \le n,\; 1 \le r \le d_i\bigr\}.
$$

When $m = 0$, $\mathrm{CM}_n(\mathbf{0})$ is the empty graph on $n$ vertices. For $m \ge 1$, select a perfect matching $M$ of $H(\mathbf{d})$ uniformly at random from all $(2m - 1)!! = (2m)! / (2^m m!)$ pairings. Each matched pair $\{(i, r), (j, s)\} \in M$ creates an undirected edge between vertices $i$ and $j$ (a self-loop if $i = j$, or a parallel edge if another pair also joins $i$ and $j$), producing a random multigraph $\mathrm{CM}_n(\mathbf{d})$ whose vertex $i$ has exact degree $d_i$ (counting each self-loop twice).

Every simple graph $G$ with degree sequence $\mathbf{d}$ arises from exactly $\prod_{i=1}^n d_i!$ distinct half-edge pairings, so conditioned on the event that $\mathrm{CM}_n(\mathbf{d})$ is simple (no self-loops or parallel edges), $\mathrm{CM}_n(\mathbf{d})$ is uniformly distributed over all simple graphs on $\{1, \dots, n\}$ with degree sequence $\mathbf{d}$.

## Depends on

None. The construction uses only finite sets and uniform random perfect matchings.

## Proof depends on

None.

## Sources

- B. Bollobás, ["A probabilistic proof of an asymptotic formula for the number of labelled regular graphs"](https://doi.org/10.1016/S0195-6698(80)80030-8), *European Journal of Combinatorics* 1 (1980), no. 4, 311–316.
- R. van der Hofstad, [*Random Graphs and Complex Networks, Volume 1*](https://doi.org/10.1017/9781316779422), Cambridge University Press, 2017, Chapter 7, Section 7.2 and Proposition 7.15.
- M. E. J. Newman, [*Networks*](https://doi.org/10.1093/oso/9780198805090.001.0001), 2nd ed., Oxford University Press, 2018, Section 12.2.
