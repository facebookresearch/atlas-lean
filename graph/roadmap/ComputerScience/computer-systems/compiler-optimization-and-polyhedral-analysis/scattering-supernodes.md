# Scattering supernodes for a band of affine rows

Consider a band of $k\ge 1$ consecutive scattering rows meeting the tiling condition, numbered locally from $1$ to $k$. For statement $S$ write row $j$ as $\phi_S^j(x)=a_S^j\cdot x+b_S^j$. Choose a positive integer tile size $\tau_j$ for each row, common to all statements.

For each original iterator occurring in the band, introduce an integer tile iterator. Write $z$ for the vector of these iterators and $a_S^j\cdot z$ for the linear part evaluated on them, omitting unused indices. The **scattering supernode** for row $j$ is

$$
Q_S^j(z)=a_S^j\cdot z.
$$

The enlarged domain at parameters $p$ consists of the pairs $(x,z)$ with $x\in D_S(p)$ satisfying, for every $1\le j\le k$,

$$
\tau_j Q_S^j(z)\le \phi_S^j(x)\le \tau_j Q_S^j(z)+\tau_j-1.
$$

For a pair $(x,z)$ in the enlarged domain, each value $Q_S^j(z)$ is the integer $\lfloor\phi_S^j(x)/\tau_j\rfloor$, so the tile coordinates of $x$ are unique when they exist. The definition does not require every $x\in D_S(p)$ to have an integer $z$ with $(x,z)$ in the enlarged domain.

The new scattering inserts $Q_S^1,\ldots,Q_S^k$ just before the band and keeps the original rows. The shift $b_S^j$ belongs to the original row, not to its supernode.

## Depends on

- [Affine loop nests and polyhedral iteration domains](affine-loop-nests-and-iteration-domains.md)
- [Dependence distances in a statement-wise affine transformation](affine-scattering-distances.md)

## Proof depends on

None.

## Sources

- U. Bondhugula, A. Hartono, J. Ramanujam and P. Sadayappan, [*A Practical Automatic Polyhedral Parallelizer and Locality Optimizer*](https://www.ece.lsu.edu/jxr/Publications-pdf/pldi08.pdf), PLDI 2008, author copy, §5.2, PDF p. 5, Algorithm 1, lines 2–8 for the enlarged domains and lines 10–16 for the inserted rows.
