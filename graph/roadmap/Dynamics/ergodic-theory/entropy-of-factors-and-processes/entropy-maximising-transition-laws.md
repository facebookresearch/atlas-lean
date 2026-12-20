# Entropy-maximising transitions on allowed paths

Fix a primitive zero-one matrix $A$ on a nonempty finite alphabet. A path must follow its allowed edges, but an invariant law on paths need not be Markov. The positive Perron vectors pick transition probabilities from the adjacency data alone. The distinction between admissibility and probability is already visible on binary paths with no consecutive ones.

## Expansion

- Let $Ar=\lambda r$, $l^\mathsf{T}A=\lambda l^\mathsf{T}$ with $l,r>0$ and $\sum_i l_i r_i=1$. Verify that $Q_{ij}=A_{ij}r_j/(\lambda r_i)$ has row sums one and stationary weights $s_i=l_i r_i$. The probability of an allowed word of $n$ symbols telescopes to $l_{i_0}r_{i_{n-1}}\lambda^{-(n-1)}$; the corresponding Parry law has rate $\ln\lambda$.
- Prove this is the **unique** maximiser among all shift-invariant Borel probabilities on the allowed one- or two-sided paths. For any such law, each conditional next-symbol law given a positive-mass finite history can use only edges out of its last vertex $i$. Its entropy is bounded by its cross-entropy against $Q_{i\cdot}$. The mean cross-entropy is $\ln\lambda$, since the terms $\ln r_i-\ln r_j$ cancel by stationarity. The finite-history conditional entropies decrease to the rate by the block chain rule. If the rate reaches the bound, every finite-history inequality is an equality. Gibbs' equality case then gives the row of $Q$ after every positive history; stationarity and uniqueness of its stationary vector fix every cylinder mass.
- For the no-$11$ graph let $p=P_{00}\in(0,1)$, so $P_{01}=1-p$ and $P_{10}=1$. The stationary weights are $(1,1-p)/(2-p)$, and the rate is $[-p\ln p-(1-p)\ln(1-p)]/(2-p)$. Its derivative has the sign of $\ln((1-p)/p^2)$, giving the unique maximum $\ln\beta$ at $p=1/\beta$ for $\beta=(1+\sqrt5)/2$.
- Identify the maximising one-sided law on the interval by $x=\sum_{k\ge0}\omega_k\beta^{-k-1}$. The first-digit intervals have interiors $(0,1/\beta)$ and $(1/\beta,1)$; their cylinder refinements shrink, with only countably many ambiguous endpoints. Greedy digits invert this map off the endpoints and their preimages, and the shift becomes $x\mapsto\{\beta x\}$ there. The pushed law has constant densities $\beta/(2-p)$ and $1/(2-p)$ on the two intervals respectively at $p=1/\beta$: their masses are the stationary weights, and subdivision by the two branches gives the same cylinder ratios as $Q$. In particular the frequency of zero digits is $1/(2-p)$ almost surely by the stationary state law and ergodicity. This interval law is mixing and has entropy $\ln\beta$.

## Depends on

- [Kolmogorov–Sinai entropy](../kolmogorov-sinai-entropy/ks-entropy.md)
- [Stationary Markov path laws and their entropy](stationary-laws-on-markov-paths.md)
- [Mod-zero isomorphism of systems](../kolmogorov-sinai-entropy/is-isomorphic-mod0.md)

## Proof depends on

- [Positive left and right Perron vectors](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)
- [Gibbs’ entropy bound](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy-le-cross-entropy.md)
- [Equality characterisation](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/cross-entropy-eq-shannon-entropy-iff.md)
- [Invariance of entropy under mod-zero isomorphism](../kolmogorov-sinai-entropy/ks-entropy-eq-of-is-isomorphic-mod0.md)

## Sources

- F. Paulin, [M2 course in ergodic theory and dynamical systems](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27, E.47 and solution, pp. 158, 161–163, and §12.3.3, Remark 12.23 and Theorem 12.24, pp. 350–354. The conditional-law argument above gives the equality case directly.
- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §11.3, Proposition 11.8, pp. 111–114, and E.11.63, Part IV(3), p. 116 (golden digits and their frequency).
- Université Paris-Saclay, [M2 ergodic theory, TD 4](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD4_TheoErg2024.pdf), 2024–25, exercise 5, pp. 1–2.
