# Row and candidate tiling TGDs

The fixed set $\Sigma_0$ of Berger, Gottlob, Pieris and Sallinger consists of the six tuple-generating dependencies below. Besides the predicates of the tiling database it uses $\mathrm{Row}$ of arity four and $\mathrm{Comp}$ and $\mathrm{CTiling}$ of arity two. Variables are local to a rule and universally quantified unless marked existential. Commas denote conjunction. The single-use variables have names here instead of underscores.

In $\mathrm{Row}(p,c,s,e)$, the intended fields are the identifier of the prefix, the identifier of the current row, its first tile and its last tile. A singleton uses its own identifier in both positions. The second rule appends a tile on the right. In the oblivious chase, each application of either rule supplies a fresh labelled null as the new row identifier.

$$
\begin{aligned}
\mathrm{Tile}(s) &\to \exists c\;\mathrm{Row}(c,c,s,s),\\
\mathrm{Row}(p,c,s,e), H(e,t) &\to \exists d\;\mathrm{Row}(c,d,s,t).
\end{aligned}
$$

The rules for $\mathrm{Comp}$ take the upper row identifier first and the lower one second:

$$
\begin{aligned}
\mathrm{Row}(c,c,s,s),\ \mathrm{Row}(d,d,t,t),\ V(s,t)
  &\to \mathrm{Comp}(c,d),\\
\mathrm{Row}(p,c,s,e),\ \mathrm{Row}(r,d,t,f),\ \mathrm{Comp}(p,r),\ V(e,f)
  &\to \mathrm{Comp}(c,d).
\end{aligned}
$$

The two arguments of $\mathrm{CTiling}$ are intended to record the bottom row identifier and the tile at its left end. The initial rule tests $\mathrm{Start}$ and $\mathrm{Right}$; only the extension rule tests $\mathrm{Left}$.

$$
\begin{aligned}
\mathrm{Row}(p,c,s,e),\ \mathrm{Start}(s),\ \mathrm{Right}(e)
  &\to \mathrm{CTiling}(c,s),\\
\mathrm{CTiling}(c,u),\ \mathrm{Row}(r,d,t,f),\ \mathrm{Comp}(c,d),\ \mathrm{Left}(t),\ \mathrm{Right}(f)
  &\to \mathrm{CTiling}(d,t).
\end{aligned}
$$

## Depends on

- [Database of a tiling system](tiling-system-database.md)
- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)
- [Oblivious and semi-oblivious chase termination](../chase-termination/oblivious-and-semi-oblivious-chase.md)

## Proof depends on

None.

## Sources

- G. Berger, G. Gottlob, A. Pieris and E. Sallinger, *The Space-Efficient Core of Vadalog*, [Oxford accepted manuscript for TODS (2022)](https://ora.ox.ac.uk/objects/uuid:2568901e-56c9-40f3-bb90-e4964e601411/files/sn009w3415), §2, pp. 5-6 (TGD syntax, semantics and fresh nulls in a chase step), §5, p. 22 (row representation and the first four rules) and p. 23 (last two rules).
- The same authors and title, [Oxford accepted manuscript for PODS (2019)](https://ora.ox.ac.uk/objects/uuid:4488ed95-c2b4-40cc-9ff2-ac97d10b0c23/files/mfcbb7ec2af4be7620b1a42ff6fdb25f8), §5, p. 10 (all six rules).
