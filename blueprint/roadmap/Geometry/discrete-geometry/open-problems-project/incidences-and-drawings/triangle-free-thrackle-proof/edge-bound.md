# The edge bound for triangle-free thrackles

If a triangle-free finite simple graph on $n>3$ vertices has a topological thrackle drawing and has $m$ edges, then

$$
m\le 1.3984(n-1).
$$

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md).
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md): triangle-freeness excludes cycle subgraphs of length three.

## Proof depends on

- [A vertex-minimal counterexample is 2-connected](vertex-minimal-counterexample.md).
- [Generalized thrackles and parity embeddings](../generalized-thrackles-and-parity-embeddings.md): Corollary 1 supplies the parity embedding in both cases.
- [Final face charges in the thrackle edge bound](final-face-charge.md): the projective-plane charge bound and total charge $2m$.
- [Euler’s inequality in the projective-plane case](projective-plane-euler-inequality.md).

## Proof outline

Take a vertex-minimal counterexample and use Corollary 1 to choose a parity embedding in the real projective plane. For the bipartite case, Fulek and Pach’s proof of Corollary 1 (p. 162) says that the graph is planar, “in which case it can be embedded in the projective plane so that every cycle is two-sided”. The discharging argument and Euler’s inequality (1) are applied in the projective plane.

The proof treats the case $(n,m)=(12,14)$ separately. Otherwise, if $f$ is the number of faces, the final face-charge estimate gives $2m\ge (7+1/48)f$. The proof combines this with $m+1\le n+f$ from (1) to obtain

$$
m\le \frac{7+1/48}{5+1/48}(n-1)\le 1.3984(n-1).
$$

## Expansion

Record the small-order base case at the start of the proof of Lemma 2 (p. 162), including the exclusion of $4$-cycles used there.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §3, Lemma 2 and its proof, pp. 162–163, including Corollary 1 and Proposition 1, p. 162, and Proposition 2, p. 163.
