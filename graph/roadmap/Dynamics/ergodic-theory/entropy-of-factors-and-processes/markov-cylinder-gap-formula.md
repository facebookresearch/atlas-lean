# A matrix power gives the gap between two Markov cylinders

Let $\mu$ be the bilateral stationary Markov law on a nonempty finite alphabet $A$, with row-stochastic matrix $P$ and stationary row probability vector $s$. Let $a,b\in\mathbb Z$ and $m,n\ge 0$ be integers with $a+m\le b$. For words $(i_0,\ldots,i_m)\in A^{m+1}$ and $(j_0,\ldots,j_n)\in A^{n+1}$, let $C$ specify $x_{a+r}=i_r$ for $0\le r\le m$ and let $D$ specify $x_{b+t}=j_t$ for $0\le t\le n$. Then

$$
\mu(C\cap D)=s_{i_0}\left(\prod_{r=1}^{m}P_{i_{r-1}i_r}\right)(P^{b-a-m})_{i_mj_0}\left(\prod_{t=1}^{n}P_{j_{t-1}j_t}\right).
$$

Empty products are $1$ and $P^0$ is the identity matrix, so the formula includes cylinders sharing an endpoint.

## Depends on

- [The bilateral stationary Markov law](bilateral-stationary-markov-law.md)
- [Bridge between finite-chain encodings](../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/bridge-between-finite-chain-encodings.md)
- [Stationary distribution](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)

## Proof depends on

None.

## Sources

- Y. Benoist and F. Paulin, Systèmes dynamiques élémentaires, École Normale Supérieure course notes (2000–03 courses), §11.2, p. 111, cylinder-intersection calculation in the proof of Lemma 11.7. The calculation uses only the cylinder weights, not primitivity. https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf
