# Upward-closed sets of markings

Fix a finite set of places, for example the places of a net as in [Place/transition Petri nets](../place-transition-petri-nets.md). A marking assigns a natural number of tokens to each place. Write $M \le M'$ if $M(p) \le M'(p)$ at every place $p$.

A set $S$ of markings is *upward closed* if $M \in S$ and $M \le M'$ imply $M' \in S$. A marking $M$ is *minimal* in $S$ if $M \in S$ and no distinct $M' \in S$ satisfies $M' \le M$.

Two upward-closed sets of markings are equal if and only if they have the same minimal markings. Either set may be empty.

## Sources

- W. Czerwiński, S. Lasota, R. Meyer, S. Muskalla, K. Narayan Kumar and P. Saivasan, [*Regular Separability of Well-Structured Transition Systems*](https://doi.org/10.4230/LIPIcs.CONCUR.2018.35), CONCUR 2018, §2, p. 35:4 (upward closure and generation by minimal elements), and §5, p. 35:13 (markings and their componentwise order).
- J. Esparza, *Petri Nets*, lecture notes, Technical University of Munich, version of 18 June 2019, <https://archive.model.in.tum.de/um/courses/petri/SS2019/PNSkript.pdf>, Definition 3.2.13 and the observation after it, p. 60 (not read; unverified).

The second source is cited for an ordinary Petri net with finitely many places and transitions; the order-theoretic statement depending only on a finite place set is derived here.
