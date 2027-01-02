# Conserved frequency for irreducible migration

Let $P$ be a backward migration matrix on a nonempty finite set $S$ of demes, with nonnegative
real entries and row sums one. Suppose $P$ is irreducible: for each $i,j\in S$ there is an
integer $n\ge 1$ with $(P^n)_{ij}>0$. No common choice of $n$ is required.

For the migration step $x\mapsto Px$ there is exactly one conserved weighted allele frequency.
Its weights are the stationary distribution $w$ of the backward lineage chain: the unique
positive left eigenvector at eigenvalue one normalized by $\sum_{i\in S} w_i=1$.
In particular, every deme has strictly positive weight. More generally, for any $u\in\mathbb R^S$,

$$
u^{\mathsf T}Px=u^{\mathsf T}x\quad\text{for every }x\in[0,1]^S
\qquad\Longleftrightarrow\qquad
u=\Bigl(\sum_{i\in S}u_i\Bigr)w.
$$

## Depends on

- [Backward migration and conserved frequencies](backward-migration-and-conserved-frequencies.md)
- [Irreducible stochastic matrix](../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-irreducible.md)
- [Stationary distribution](../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)

## Proof depends on

- [Paths from positive matrix powers](../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/exists-path-of-mat-pow-pos.md)
- [Irreducibility passes to the transpose](../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/is-irreducible-transpose.md)
- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius.md)
- [Uniqueness of a stationary vector of mass one with a state reachable from all](../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/eq-of-vec-mul-eq-self-of-reachable.md)

## Sources

The classification of conserved frequencies, including the extension to signed weights, is derived here.

For the backward migration matrix:

- T. Nagylaki, The strong-migration limit in geographically structured populations, J. Math. Biol. 9 (1980), 101–114. <https://doi.org/10.1007/BF00275916>

For Perron–Frobenius theory of irreducible nonnegative matrices:

- E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer (1981), Chapter 1.
