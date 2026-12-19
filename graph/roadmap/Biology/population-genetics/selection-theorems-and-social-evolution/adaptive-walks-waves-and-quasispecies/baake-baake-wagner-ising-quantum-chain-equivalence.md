# Baake–Baake–Wagner equivalence of mutation–selection models and the Ising quantum chain

The parallel mutation–selection model on binary sequences is mathematically equivalent to an Ising quantum chain in a transverse field: mean fitness equals the ground-state energy, and the error threshold becomes a quantum phase transition, as Baake, Baake and Wagner showed.

Let types be sequences $\sigma \in \{\pm 1\}^L$, let the population density evolve by the parallel (decoupled) mutation–selection equation with an arbitrary fitness function $r(\sigma)$ of the spins and mutation flipping each site independently at rate $\mu > 0$.

**Theorem (Baake, Baake and Wagner, 1997).** Under the hypotheses above, writing $H = -\sum_\sigma r(\sigma)|\sigma\rangle\langle\sigma| - \mu\sum_{i=1}^L(\sigma_i^x - 1)$, the equilibrium population is the Perron vector of $-H$ and

$$
\bar r_{\mathrm{eq}} = -E_0(H) = \lambda_{\max}\Big(\sum_\sigma r(\sigma)|\sigma\rangle\langle\sigma| + \mu\sum_{i=1}^L(\sigma_i^x - 1)\Big),
$$

where $\sigma_i^x$ are Pauli matrices; thus the mutation–selection equilibrium is the ground state of an Ising chain in a transverse field $\mu$, and the error threshold of the evolution model corresponds to the quantum phase transition of the chain as $L \to \infty$.

## Depends on

- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius.md)

## Proof depends on

- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius.md)
- [Interior equilibrium of the master-sequence frequency](../../../population-dynamics/eigen-s-quasispecies-error-threshold/master-equilibrium.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Parallel mutation–selection operator on sequence space.
2. Mapping to a transverse-field Ising Hamiltonian.
3. Mean fitness as ground-state energy and error threshold.

## Sources

- [E. Baake, M. Baake and H. Wagner, *Ising quantum chain is equivalent to a model of biological evolution*, Phys. Rev. Lett. 78 (1997), 559–562](https://doi.org/10.1103/PhysRevLett.78.559)
