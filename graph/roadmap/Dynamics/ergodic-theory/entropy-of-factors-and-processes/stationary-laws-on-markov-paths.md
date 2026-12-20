# Stationary laws on finite Markov paths

A row-stochastic matrix $P$ gives transition probabilities, not the probability of the initial state. Choose a stationary row probability $sP=s$ on a nonempty finite alphabet. On either the one-sided or the two-sided path space use its product Borel σ-algebra and the left shift. A word can have probability zero even when each of its edges is allowed by the matrix: the starting state must be visible to $s$.

## Expansion

- Construct the unique stationary law with interval-cylinder weights $s_{i_0}\prod_{k=1}^{m}P_{i_{k-1}i_k}$. Summing out the right endpoint uses row sums; summing out the left uses stationarity. Thus forgetting negative coordinates sends the bilateral law to the unilateral law and commutes with shift. Its support in each model consists exactly of paths in $\{i:s_i>0\}$ using positive-probability edges.
- Characterise ergodicity by irreducibility **on the support of $s$**. Stationary edge flow balances at every vertex, so on the finite support there is no flow between distinct communicating classes (apply balance to a source class and remove it). Two supported classes give a nontrivial invariant event modulo zero. When there is one supported class, restrict $P$ to it. For each starting state $i$ in that class the Cesàro means of row $i$ of $P^n$ tend to $s$: take expectations of the bounded empirical state frequencies in the irreducible-chain strong law. This imposes no convergence requirement on rows starting outside the support. For two separated cylinders the gap contributes one matrix-power entry; Cesàro convergence gives the ergodic correlation test, first on cylinders and then by approximation. The identity matrix with two positive initial weights is not ergodic; a point mass on one of those same states is.
- On one supported irreducible class the shift mixes exactly when the period is one. Then a common power of the restricted matrix is strictly positive and ordinary convergence of powers factors the two cylinder probabilities. For period $d>1$ the cyclic classes give a periodic observable. In particular the stationary alternation of two symbols is ergodic, but not mixing.
- In the ergodic case the time frequency of edge $ij$ tends almost surely to $s_iP_{ij}$ by Birkhoff on its cylinder. The edge law determines $s$ and all rows it sees, so distinct ergodic stationary Markov path laws are mutually singular; changing only a row of zero stationary weight leaves the law unchanged.
- For any stationary $s$, the length-$n$ word entropy is $H(s)+(n-1)\sum_i s_i H(P_{i\cdot})$, by conditioning successively on the current symbol. The system entropy on either space is therefore $-\sum_{i,j}s_iP_{ij}\ln P_{ij}$ (zero-weight terms omitted). The time-zero partition generates by nonnegative-time observations on unilateral paths, by **integer** times on bilateral paths; equal rates do not make the projection an isomorphism.

## Depends on

- [Kolmogorov–Sinai entropy](../kolmogorov-sinai-entropy/ks-entropy.md)
- [Finite transition matrices and kernels](../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/bridge-between-finite-chain-encodings.md)
- [Stationary probability](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)
- [One-sided shift](../mixing/shift.md)
- [Bilateral shift](../mixing/two-sided-shift.md)
- [Mixing of a measured system](../mixing/is-mixing.md)

## Proof depends on

- [Ergodicity from Cesàro correlations on a generating class](../ergodic-theorems-and-averages/orbit-averages-in-discrete-and-continuous-time/visit-frequency-tests-of-ergodicity/ergodicity-from-visit-frequencies.md)
- [Consistent finite-dimensional laws](../../../Probability/foundations/kolmogorov-extension-theorem/kolmogorov-extension.md)
- [State frequencies on an irreducible class, including the periodic case](../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/occupation-strong-law-for-a-finite-irreducible-markov-chain.md)
- [Primitive stochastic powers](../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/tendsto-pow-apply.md)
- [Pointwise ergodic theorem](../ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)
- [One-sided generator theorem](../kolmogorov-sinai-entropy/ks-entropy-eq-entropy-rel-of-is-strong-g.md)
- [Bilateral generator theorem](../kolmogorov-sinai-entropy/ks-entropy-eq-entropy-rel-of-is-generato.md)
- [Information in finite observations](information-in-orbit-names.md)

## Sources

- F. Paulin, [M2 course in ergodic theory and dynamical systems](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27, §6.1, Lemmas 6.2–6.3, Propositions 6.4–6.5 and E.41, pp. 146–151; E.43–46 and discussion, pp. 157–161. Full support alone does not imply irreducibility in E.45.
- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §11.2 and E.11.61–62, pp. 109–111, 114–115 (translated from its column convention).
- F. Paulin, [M2 course in topological and differentiable dynamics](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_SysDynM2.pdf), 2022–23, §6.4.2, pp. 183–187.
