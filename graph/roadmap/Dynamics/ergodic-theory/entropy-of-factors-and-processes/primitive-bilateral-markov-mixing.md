# A primitive bilateral Markov shift is mixing

Let $A$ be a nonempty finite alphabet, $P$ a row-stochastic matrix on $A$, and $s$ a stationary row probability vector for $P$. Suppose $P$ is primitive: there is an integer $r\ge 1$ for which every entry of $P^r$ is strictly positive. Let $\mu$ be the bilateral stationary Markov law of $(P,s)$ and $T$ the left shift on $A^{\mathbb Z}$. Then $T$ is mixing for $\mu$: for every pair of Borel sets $B,C\subseteq A^{\mathbb Z}$,

$$
\lim_{N\to\infty}\mu(B\cap T^{-N}C)=\mu(B)\mu(C),
$$

where $T^{-N}C$ denotes the preimage of $C$ under $T^N$.

## Depends on

- [The bilateral stationary Markov law](bilateral-stationary-markov-law.md)
- [Bridge between finite-chain encodings](../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/bridge-between-finite-chain-encodings.md)
- [Stationary distribution](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)
- [The two-sided left shift](../mixing/two-sided-shift.md)
- [Strong mixing](../mixing/is-mixing.md)

## Proof depends on

- [A matrix power gives the gap between two Markov cylinders](markov-cylinder-gap-formula.md)
- [Convergence of matrix powers to the stationary distribution](../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/tendsto-pow-apply.md)

## Sources

- Y. Benoist and F. Paulin, Systèmes dynamiques élémentaires, École Normale Supérieure course notes (2000–03 courses), §11.2, Lemma 11.7, p. 111. https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf
