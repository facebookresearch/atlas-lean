# Wilton, Carmi and Hobolth's theorem that the SMC' matches the ancestral recombination graph at recombination sites

At a recombination breakpoint of a pair of sequences, the joint law of the coalescence times on its two sides is the same under the SMC$'$ as under the ancestral recombination graph, and differs under the SMC.

Consider two sequences under the ancestral recombination graph with pair coalescence rate $1$ and recombination at rate $\rho/2$ per lineage per unit of sequence, and its pairwise sequentially Markov approximations SMC and SMC$'$. At a point where a recombination event occurs in the genealogy of the pair, let $S$ and $T$ be the coalescence times immediately to the left and to the right of the breakpoint; formally, this is the two-locus model conditioned on its first event being a recombination, in the limit $\rho \to 0$.

**Theorem (Wilton, Carmi and Hobolth, 2015).** The joint law of $(S,T)$ at a recombination site is the same under the SMC$'$ and, marginally, under the ancestral recombination graph; in both $P(S = T) = 1/3$, and conditionally on $S \ne T$,

$$
(S,T) \overset{d}{=} \bigl(X_1 + X_2 + RX_3,\ X_1 + X_2 + (1-R)X_3\bigr), \qquad X_1, X_3 \sim \mathrm{Exp}(1),\ X_2 \sim \mathrm{Exp}(3),\ R \sim \mathrm{Bernoulli}(1/2),
$$

all independent, whereas under the SMC $(S,T) \overset{d}{=} (Y_1 + Y_2, Y_1 + Y_3)$ with $Y_1, Y_2, Y_3$ independent $\mathrm{Exp}(1)$. Since in all three models a recombination occurs in $(x, x + dx)$ with probability $\rho s\,dx$ given the coalescence time $s$ at $x$ (total branch length $2s$ at rate $\rho/2$ per lineage), the conditional law of the coalescence time at $x + dx$ given that at $x$ agrees for the ARG and the SMC$'$: for a pair of sequences, the SMC$'$ is the canonical first-order sequentially Markov approximation of the ARG. The statement concerns this local transition kernel, not the joint law at two points a finite distance apart.

## Depends on

- [Pairwise sequentially Markov coalescents SMC and SMC′](../../two-locus-coalescent/sequentially-markov-coalescent-smc-smc-pairwise.md)
- [The marginal genealogy at each locus of the ancestral recombination graph is Kingman's](../../partition-valued-kingman-coalescent/marginal-genealogy-at-each-locus-of-the-arg-is-k.md)

## Proof depends on

- [Rate matrix of the two-locus coalescent](../../two-locus-coalescent/two-locus-rate.md)
- [Kolmogorov forward equation](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/has-deriv-at-ctmc-transition-forward.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The pairwise ARG as a two-locus continuous-time Markov chain, and the SMC and SMC$'$ as sequential constructions of local trees.
2. The two-locus chains conditioned on a first recombination event in the limit $\rho \to 0$, and the equality of their transition structures from the recombined state for the ARG and the SMC$'$.
3. Derivation of the conditional representation with rates $3/2$ out of the recombined state, the SMC comparison, and the canonical first-order Markov approximation.

## Sources

- [Wilton, Carmi and Hobolth, *The SMC′ Is a Highly Accurate Approximation to the Ancestral Recombination Graph*, Genetics (2015)](https://doi.org/10.1534/genetics.114.173898)
