# Stationary laws on finite Markov paths

A row-stochastic matrix $P$ gives transition probabilities, not the probability of the initial state. Choose a stationary row probability $sP=s$ on a nonempty finite alphabet. On either the one-sided or the two-sided path space use its product Borel σ-algebra and the left shift. A word can have probability zero even when each of its edges is allowed by the matrix: the starting state must be visible to $s$.

## Expansion

- For the bilateral cylinder weights, right-endpoint consistency follows from the row sums and left-endpoint consistency from $sP=s$. Identify the pushforward that forgets negative coordinates as the unique unilateral law with the same interval-cylinder weights, and verify that the projection commutes with the shifts. In each product topology, identify the support as precisely the paths whose symbols all lie in $S=\{i:s_i>0\}$ and whose consecutive transitions have positive probability.
- Characterize ergodicity by irreducibility on $S$. Show that the stationary edge weights $s_iP_{ij}$ balance at every vertex, that $S$ is closed under positive transitions, and that distinct communicating classes in $S$ exchange no flow by successively removing source classes. With two supported classes, use class membership to give an invariant event modulo null sets of probability strictly between zero and one. With one supported class, apply the occupation strong law to the restricted chain and take expectations of the bounded empirical frequencies to obtain Cesàro convergence of the rows started in $S$ to $s$. No convergence is required for rows started outside $S$. Use the gap identity and the generating-cylinder Cesàro correlation criterion to pass from cylinder correlations to ergodicity. Contrast the identity matrix with two positive stationary weights and the same matrix with a point-mass stationary law.
- On a single supported class, relate period one to a strictly positive power of the restricted transition matrix. Apply primitive mixing to the restricted bilateral law and transfer it to the unilateral projection; ordinary convergence of the restricted matrix powers factors the cylinder probabilities. For period $d>1$, use the cyclic classes to obtain a periodic observable that obstructs mixing. The stationary two-symbol alternation is ergodic but not mixing.
- For an ergodic stationary law, apply Birkhoff to the time-zero edge cylinder to get almost-sure edge frequencies $s_iP_{ij}$. Recover $s$ by taking row sums of the edge law, and recover the transition row at precisely those states with $s_i>0$ by dividing by $s_i$. Use the resulting disjoint frequency events to prove mutual singularity of distinct ergodic stationary Markov path laws. Changes confined to rows of zero stationary weight do not change the path law.
- For arbitrary stationary $s$ and every integer $n\ge 1$, use successive conditioning to obtain the length-$n$ word entropy $H(s)+(n-1)\sum_i s_iH(P_{i\cdot})$, where $H$ is Shannon entropy with natural logarithms. Deduce the system entropy $-\sum_{(i,j):\,s_iP_{ij}>0}s_iP_{ij}\ln P_{ij}$ without a primitivity assumption, in both models. Verify that the time-zero partition generates by observations at nonnegative times in the unilateral model and at integer times in the bilateral model, and apply the respective generator theorems. Equality of entropy rates does not imply that the projection is an isomorphism.

## Depends on


- [Kolmogorov–Sinai entropy](../kolmogorov-sinai-entropy/ks-entropy.md)
- [Finite transition matrices and kernels](../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/bridge-between-finite-chain-encodings.md)
- [Stationary probability](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)
- [One-sided shift](../mixing/shift.md)
- [Bilateral shift](../mixing/two-sided-shift.md)
- [Mixing of a measured system](../mixing/is-mixing.md)
- [The bilateral stationary Markov law](bilateral-stationary-markov-law.md)

## Proof depends on


- [Ergodicity from Cesàro correlations on a generating class](../ergodic-theorems-and-averages/orbit-averages-in-discrete-and-continuous-time/visit-frequency-tests-of-ergodicity/ergodicity-from-visit-frequencies.md)
- [Consistent finite-dimensional laws](../../../Probability/foundations/kolmogorov-extension-theorem/kolmogorov-extension.md)
- [State frequencies on an irreducible class, including the periodic case](../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/occupation-strong-law-for-a-finite-irreducible-markov-chain.md)
- [Primitive stochastic powers](../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/tendsto-pow-apply.md)
- [Pointwise ergodic theorem](../ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)
- [One-sided generator theorem](../kolmogorov-sinai-entropy/ks-entropy-eq-entropy-rel-of-is-strong-g.md)
- [Bilateral generator theorem](../kolmogorov-sinai-entropy/ks-entropy-eq-entropy-rel-of-is-generato.md)
- [Information in finite observations](information-in-orbit-names.md)
- [A matrix power gives the gap between two Markov cylinders](markov-cylinder-gap-formula.md)
- [A primitive bilateral Markov shift is mixing](primitive-bilateral-markov-mixing.md)

## Sources

- F. Paulin, [M2 course in ergodic theory and dynamical systems](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27, §6.1, Lemmas 6.2–6.3, Propositions 6.4–6.5 and E.41, pp. 146–151; E.43–46 and discussion, pp. 157–161. Full support alone does not imply irreducibility in E.45.
- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §11.2 and E.11.61–62, pp. 109–111, 114–115 (translated from its column convention).
- F. Paulin, [M2 course in topological and differentiable dynamics](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_SysDynM2.pdf), 2022–23, §6.4.2, pp. 183–187.
