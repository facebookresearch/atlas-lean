# Switching to a prescribed highest-degree neighborhood

In a labelled degree realization
let the neighbors of $x$ contain $F$ and lie in $A$. Take a target $T$ between $F$ and $A$,
excluding $x$, of size $d(x)$, whose optional members have degree at least that of every
eligible vertex outside $T$ other than $x$. A sequence of valid switches reaches $T$ in as
many steps as there are initially missing target neighbors, without violating the constraints.

## Sources

- H. Kim et al., *Degree-based graph construction*, [§3, Theorem 6, p. 7](https://arxiv.org/pdf/0905.4892v2#page=7), for the highest-degree allowed neighborhood.
- P. L. Erdős et al., *Constructing, sampling and counting graphical realizations of restricted degree sequences*, [§2, (2.1), p. 3](https://arxiv.org/pdf/1301.7523v3#page=3), for the two-edge switch, and [§3, Lemma 3.1, p. 8](https://arxiv.org/pdf/1301.7523v3#page=8), for the exchange of one neighbor by one switch. The fixed-neighbor and exact step-count statement is not stated there and is proved here.
