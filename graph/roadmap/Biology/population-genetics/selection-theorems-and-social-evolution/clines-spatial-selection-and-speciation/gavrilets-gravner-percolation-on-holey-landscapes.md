# Gavrilets–Gravner percolation on the fitness hypercube and reproductive isolation

If each genotype in a high-dimensional hypercube is viable independently with a fixed probability, then above a threshold of order one over the number of loci the viable genotypes form a giant connected network along which populations can diverge to reproductive isolation without crossing valleys.

Let genotypes be vertices of the hypercube $\{0,1\}^L$, adjacent when they differ at one locus, and let each genotype be viable independently with probability $p \in (0,1)$; call two genotypes reproductively isolated if they differ at more than $K$ loci, and model evolution as a random walk on viable genotypes.

**Theorem (Gavrilets and Gravner, 1997).** Under the hypotheses above, as $L \to \infty$ with $p = c/L$, the subgraph of viable genotypes has a component containing a positive fraction of viable genotypes if $c > 1$, and only small components if $c < 1$:

$$
p\,L > 1 \implies \text{a giant viable component spans genotypes at distance of order } L,
$$

so for $pL > 1$ populations can evolve along neutral ridges to genotypes reproductively isolated from their ancestors, giving a holey-landscape model of speciation.

## Depends on

None.

## Proof depends on

- [Extinction probability of a Galton–Watson process](../../../../Probability/branching-processes/galton-watson-process/extinction-prob.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Random viability on the hypercube.
2. Percolation threshold for a giant viable component.
3. Divergence to reproductive isolation along the network.

## Sources

- [S. Gavrilets and J. Gravner, *Percolation on the fitness hypercube and the evolution of reproductive isolation*, J. Theor. Biol. 184 (1997), 51–64](https://doi.org/10.1006/jtbi.1996.0242)
