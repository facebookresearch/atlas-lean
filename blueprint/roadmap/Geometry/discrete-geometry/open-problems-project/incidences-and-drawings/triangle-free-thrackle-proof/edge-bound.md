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
- [Generalized thrackles and parity embeddings](../generalized-thrackles-and-parity-embeddings.md): Corollary 1 supplies the parity embedding for the nonbipartite case.
- [Bipartite generalized thrackles and plane embeddings](bipartite-generalized-thrackles.md): the bipartite case uses a plane embedding.
- [Final face charges in the thrackle edge bound](final-face-charge.md): the projective-plane charge bound and total charge $2m$.
- [Euler’s inequality in the projective-plane case](projective-plane-euler-inequality.md).

## Proof outline

For the projective-plane discharging argument, the proof treats the case $(n,m)=(12,14)$ separately. Otherwise, if $f$ is the number of faces, the final charge bound and preservation of total charge give $2m\ge (7+1/48)f$. The proof combines this with $m+1\le n+f$ from (1) to obtain

$$
m\le \frac{7+1/48}{5+1/48}(n-1)\le 1.3984(n-1).
$$

## Expansion

Supply the numerical finish for the bipartite branch from a settling source. The proceedings specify a plane embedding with even faces on p. 162, then present the projective-plane count (1) and discharging argument. The bound $\lfloor 3n/2\rfloor-3$ stated by Lovász–Pach–Szegedy for bipartite thrackles is not the required uniform coefficient. Record the planar face-counting step that gives the requisite bound, or a source spelling out how to apply the same charge argument to the planar embedding.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §3, Lemma 2 and its proof, pp. 162–163, including Corollary 1 and Proposition 1, p. 162, and Proposition 2, p. 163.
- L. Lovász, J. Pach, and M. Szegedy, [*On Conway's Thrackle Conjecture*](https://doi.org/10.1007/PL00009322), *Discrete & Computational Geometry* 18 (1997), §4, p. 373, for the earlier bound on bipartite thrackles.
