# The bilateral stationary Markov law

Let $A$ be a nonempty finite set with the discrete topology, $P=(P_{ij})_{i,j\in A}$ a row-stochastic matrix, and $s=(s_i)_{i\in A}$ a row probability vector with $sP=s$. On $A^{\mathbb Z}$ with its product Borel sigma-algebra, let $T$ be the left shift, $(Tx)_k=x_{k+1}$. There is a unique Borel probability measure $\mu$ assigning the following masses, and it is invariant under $T$: for every $a\in\mathbb Z$, $m\ge 0$, and word $(i_0,\ldots,i_m)\in A^{m+1}$,

$$
\mu\{x:x_{a+r}=i_r\text{ for }0\le r\le m\}=s_{i_0}\prod_{r=1}^{m}P_{i_{r-1}i_r}.
$$

The empty product is $1$. No positivity of the individual weights $s_i$ is required.

## Depends on

- [Bridge between finite-chain encodings](../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/bridge-between-finite-chain-encodings.md)
- [Stationary distribution](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)
- [The two-sided left shift](../mixing/two-sided-shift.md)

## Proof depends on

- [Kolmogorov extension theorem](../../../Probability/foundations/kolmogorov-extension-theorem/kolmogorov-extension.md)

## Sources

- Y. Benoist and F. Paulin, Systèmes dynamiques élémentaires, École Normale Supérieure course notes (2000–03 courses), §11.2, pp. 109–110, cylinder construction and remark on removing primitivity; row convention by reversing the index order. https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf
