# Banavar-Maritan-Rinaldo efficient transport network scaling theorem

Banavar, Maritan and Rinaldo proved that a network supplying the $L^D$ sites of a region from one source holds total flow volume at least of order $L^{D+1}$, attained by directed networks; equating volume with mass gives metabolic rate $\propto M^{D/(D+1)}$.

Let $\Omega\subset\mathbb{R}^D$, $D\ge1$, be a bounded region with nonempty interior and Lipschitz boundary, let $\Lambda_L=\mathbb{Z}^D\cap L\Omega$, and let a connected nearest-neighbour network on $\Lambda_L$ deliver unit flux from a source $x_0\in\Lambda_L$ to every site with flux conserved, so that its total transported volume is $C=\sum_{i\in\Lambda_L}\ell_i$, where $\ell_i$ is the network path length from $x_0$ to $i$.

**Theorem (Banavar, Maritan and Rinaldo, 1999).** Under the hypotheses above there are constants $c_1,c_2>0$ independent of $L$ such that for all large $L$

$$
C\ge c_1L^{D+1},
$$

and $C\le c_2L^{D+1}$ when every path is directed (lattice-geodesic in $\ell^1$). If metabolic rate is proportional to $|\Lambda_L|\asymp L^D$ and body mass to $C$, efficient networks give $B\propto M^{D/(D+1)}$, i.e. $M^{3/4}$ for $D=3$.

## Depends on

None.

## Proof depends on

- [Lattice-point count of a dilate with boundary error](../../../../Geometry/discrete-geometry/part-01/lattice-points-in-dilated-regions/lattice-point-count-asymptotics.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Network on the lattice sites of a dilated region supplying unit consumption at every site from one source, with total transported volume equal to the sum of path lengths
2. Lower bound by Euclidean distances and lattice-point counting in dilated regions
3. Matching upper bound for directed networks and the D/(D+1) allometric exponent

## Sources

- [J. R. Banavar, A. Maritan and A. Rinaldo, *Size and form in efficient transportation networks*, Nature 399 (1999), 130-132](https://doi.org/10.1038/20144)
