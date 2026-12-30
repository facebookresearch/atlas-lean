# Zero migration drift of a weighted frequency

Let $S$ be a nonempty finite set of demes. For each $i\ne j$ let $q_{ij}\ge 0$ be the real rate
at which a lineage in deme $i$ jumps back to deme $j$. Set $q_{ii}=-\sum_{j\ne i}q_{ij}$ and
write $Q=(q_{ij})_{i,j\in S}$ for the rate matrix. At allele frequencies $x\in[0,1]^S$, take
the migration component of the drift in deme $i$ to be

$$
b_i(x)=\sum_{j\ne i}q_{ij}(x_j-x_i).
$$

For fixed real weights $w=(w_i)_{i\in S}$, the migration drift of $\sum_i w_i x_i$ vanishes at
every frequency vector exactly when $w^{\mathsf T}Q=0$:

$$
\sum_{i\in S}w_i b_i(x)=0\quad\text{for every }x\in[0,1]^S
\qquad\Longleftrightarrow\qquad w^{\mathsf T}Q=0.
$$

When $w$ is a probability distribution on the demes, this is the zero-drift criterion for the
weighted allele frequency.

## Depends on

- [Rate matrix](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Probability distribution on a finite state space](../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/distribution.md)

## Proof depends on

- [Backward migration and conserved frequencies](backward-migration-and-conserved-frequencies.md)

## Sources

The continuous-time zero-drift criterion is derived here.

For the backward migration matrix in the discrete-time prerequisite:

- T. Nagylaki, The strong-migration limit in geographically structured populations, J. Math. Biol. 9 (1980), 101–114. <https://doi.org/10.1007/BF00275916>
