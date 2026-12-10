# Final face charges in the thrackle edge bound

Let $G$ be a finite simple, $2$-connected, nonbipartite, triangle-free graph on $n>3$ vertices that admits a topological thrackle drawing. Fix a parity embedding of $G$ in the real projective plane. Exclude the case where $G$ has $12$ vertices and $14$ edges. After the first and second charges, transfer another $1/288$ across each edge of the embedding with a face of size at least $8$ on one side and a face of size $6$ on the other, from the former face to the latter. Each face has final charge at least $7+1/48$. If $G$ has $m$ edges and the embedding has $f$ faces, the total charge remains $2m$, so

$$
2m\ge (7+1/48)f.
$$

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md)
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md)
- [$k$-vertex-connected graph](../../../../../GraphTheory/paths-cycles-connectivity/vertex-connectivity/is-vertex-connected.md), with $k=2$
- [Bipartite graphs are the graphs without odd cycles](../../../../../GraphTheory/social-networks/balance-of-signed-graphs/is-bipartite-iff-forall-is-cycle-even.md)
- [Parity embedding in the projective plane](../projective-plane-parity-embedding.md)
- [Face size in a graph embedding](../face-size-in-a-graph-embedding.md)
- [First face charge in the thrackle edge bound](../first-face-charge-in-the-thrackle-edge-bound.md).
- [The 1/24 transfer between large faces](second-face-charge.md).

## Proof depends on

- [Every face has first charge at least seven](first-charge-lower-bound.md).
- [The only short face sizes in the projective-plane case](short-face-sizes.md).
- [Adjacent large faces cannot both have first charge seven](../adjacent-large-faces-cannot-both-have-charge-seven.md): Proposition 2 excludes this for distinct adjacent faces outside the stated exception.
- [Short facial walks in a parity-embedded thrackle](../short-facial-walks-in-parity-embedded-thrackles.md).
- [The charge retained by a donor in the 1/24 step](second-charge-donor-bound.md).

## Expansion

Spell out the $1/24$ receipts of a large face with first charge exactly $7$. Then check the $1/288$ transfers separately for $6$-faces, $8$-faces, and larger faces, including the loss bound when the size can exceed $8$. Record the initial double count of edge sides, with multiplicities, and conservation under the three transfers.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §3, projective-plane setting and Proposition 1, p. 162; Proposition 2 and the last two discharging steps in the proof of Lemma 2, p. 163.
