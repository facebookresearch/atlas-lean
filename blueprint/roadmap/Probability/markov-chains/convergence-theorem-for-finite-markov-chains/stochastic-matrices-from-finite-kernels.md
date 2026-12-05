# Stochastic matrices from finite kernels

Let $S=\{0,\ldots,M\}$ with every subset measurable. A Markov kernel $K$ from $S$ to $S$ determines a [stochastic matrix](../kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md) by taking singleton masses:

$$P_K(i,j)=K(i,\{j\}).$$

The entries are nonnegative, and the singleton sets partition $S$. Thus the sum of row $i$ is $K(i,S)=1$. The kernel can be recovered from this matrix: for every $B\subseteq S$, finite additivity gives $K(i,B)=\sum_{j\in B}P_K(i,j)$. Conversely the [matrix-to-kernel construction](../finite-markov-chains/finite-chain-kernel.md) puts mass $P(i,j)$ at $j$, so taking singleton masses recovers the original matrix $P$. Hence these maps are inverse, not just maps preserving the transition law for a particular initial state.

The [underlying real matrix](to-matrix.md) of a stochastic matrix records precisely its entries. Given a real matrix with nonnegative entries and unit row sums, those conditions equip it with the stochastic-matrix structure without changing any entries. Thus one may equally use such a real matrix in the correspondence.

## Depends on

- [Stochastic matrix](../kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Underlying matrix of a stochastic matrix](to-matrix.md)
- [Transition kernel of a stochastic matrix](../finite-markov-chains/finite-chain-kernel.md)

## Proof depends on

- [A finite kernel sums the transition probabilities into a set](../finite-markov-chains/finite-chain-kernel-apply.md)

## Sources

- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://doi.org/10.1002/9780470316658), Wiley, 1986, Chapter 4, §1, definitions (1.12)–(1.14), p. 158. On a finite discrete state space each measure in the transition function is determined by its singleton masses.
- J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, for the matrix form of chains.
