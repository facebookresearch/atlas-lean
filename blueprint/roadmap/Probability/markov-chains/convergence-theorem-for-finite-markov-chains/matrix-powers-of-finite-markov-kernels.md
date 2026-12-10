# Matrix powers of finite Markov kernels

Let $P,Q$ be stochastic matrices on $S=\{0,\ldots,M\}$ with the discrete sigma-algebra, and let $K_P,K_Q$ be their [corresponding Markov kernels](stochastic-matrices-from-finite-kernels.md). Use row transition probabilities: read $K_Q\circ K_P$ as a step using $K_P$ followed by a step using $K_Q$. Then

$$ (K_Q\circ K_P)(i,B)=\sum_{j\in S}P(i,j)K_Q(j,B)=\sum_{k\in B}(PQ)(i,k) $$

for every $i\in S$ and $B\subseteq S$. Thus $K_Q\circ K_P=K_{PQ}$. In particular, the $n$-fold iterate $K_P^n$ satisfies $K_P^n(i,\{j\})=(P^n)(i,j)$ for every integer $n\ge0$.

The product $PQ$ has nonnegative entries and unit row sums: summing each row over the final state first uses the row sums of $Q$ and then those of $P$. The composition formula follows by substituting $K_Q(j,B)=\sum_{k\in B}Q(j,k)$ and interchanging the two finite sums. The identity matrix has kernel $i\mapsto\delta_i$, so the power identity includes $n=0$; composing one more step proves it by induction. The [underlying real matrices of stochastic powers](to-matrix-pow.md) are the ordinary matrix powers. The [ergodicity–primitivity criterion](is-ergodic-iff-is-primitive.md) therefore has the same content in the kernel encoding: some positive iterate assigns strictly positive mass to every singleton from every starting state.

## Depends on

- [Stochastic matrices from finite kernels](stochastic-matrices-from-finite-kernels.md)

## Proof depends on

- [A finite kernel sums the transition probabilities into a set](../finite-markov-chains/finite-chain-kernel-apply.md)
- [Underlying matrix of a stochastic matrix power](to-matrix-pow.md)
- [Ergodicity is primitivity of the transition matrix](is-ergodic-iff-is-primitive.md)

## Sources

- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://doi.org/10.1002/9780470316658), Wiley, 1986, Chapter 4, §1, (1.4) and (1.6), p. 156, and §2, (2.7) and (2.9), p. 163. For finite state spaces the kernel integrals in these formulas are the finite sums above.
