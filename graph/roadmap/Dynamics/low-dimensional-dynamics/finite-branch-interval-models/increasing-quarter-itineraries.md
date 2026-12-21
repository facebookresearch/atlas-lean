# Itineraries on four half-open quarters

On $[0,1)$ let $J_i=[(i-1)/4,i/4)$ for $1\le i\le4$. A map $S$ increases on each quarter but jumps at the cuts. Its stationary length law gives all four quarters equal mass. Neither that marginal nor the fact that every finite allowed word occurs tells us the entropy maximum, or even which infinite paths are names of points.

## Expansion

- In order on the quarters put $S(x)=2x,\ 4x-1,\ 4x-2,\ 2x-1$. The images are the lower half, the whole interval, the whole interval, and the upper half, always closed on the left only. Thus $1/4,1/2,3/4$ map to $0,0,1/2$. Over each half the inverse slopes sum to $1/2+1/4+1/4=1$; length $m$ is invariant.
- From $1,2,3,4$ the allowed successors are respectively $12,1234,1234,34$ (lists of labels). Let $P$ be uniform on the allowed successors in each row. Repeated affine pullback of the last quarter gives a half-open word cell of length $\tfrac14 P_{i_0 i_1}\cdots P_{i_{n-1}i_n}$ for an allowed word, empty for a forbidden transition. Thus the length law of names is a stationary Markov law, not an independent sequence.
- The itinerary is a Borel bijection onto the allowed paths **not eventually constant at 4**, intertwining $S$ with the left shift. Closures of prefix cells shrink to a point. If that point is excluded from some cell, it is the right endpoint approached from the left. The left limit at the right end of quarter 1 is $1/2$ from below, then 1 from below; for quarters 2, 3 and 4 it is immediately 1 from below. At that side of 1 the remaining labels are all 4. Conversely a tail $444\ldots$ would require an iterate equal to the excluded point 1. The closure construction gives a Borel inverse on the image, not an everywhere inverse on the compact path space.
- The length law mixes: $P^2$ is positive, and entries of $P^k$ across a gap between cylinder events tend to the stationary quarter weights $1/4$. Cylinders generate; mixing implies ergodicity and hence uniqueness among invariant probabilities absolutely continuous with respect to length, by integrating the almost-sure limits of bounded ergodic averages against such a probability. The $(n+1)$-letter block entropy is $\ln4+n(\ln2+\ln4)/2$, so the metric entropy is $\tfrac32\ln2$.
- For the zero-one allowed-edge matrix the positive right vector $v=(1,2,2,1)$ and left vector $(1,1,1,1)$ have eigenvalue 3. The Parry transition on an allowed edge is $v_j/(3v_i)$ and its stationary masses are $(1,2,2,1)/6$. This law assigns zero to each eventually-4 path (the $4\to4$ probability is $1/3$), so it returns to the interval with its entropy $\ln3$. Every invariant interval law identifies with its own itinerary law, even one charging a break. Uniqueness of the maximum on these primitive paths therefore gives uniqueness on the interval. Length is not the maximiser.

## Depends on

- [The one-sided shift](../../ergodic-theory/mixing/shift.md)
- [A finite-state Markov chain with a specified transition matrix](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Stationary distributions](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)
- [Strong mixing](../../ergodic-theory/mixing/is-mixing.md)
- [Kolmogorov–Sinai entropy](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy.md)

## Proof depends on

- [Measurable injections from standard Borel spaces into countably separated spaces are measurable embeddings](../../../MeasureTheory/measures/measurable-embeddings-of-standard-borel-spaces.md)
- [Finite forward generators](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy-eq-entropy-rel-of-is-strong-g.md)
- [Entropy under measured isomorphism](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy-eq-of-is-isomorphic-mod0.md)
- [Convergence of primitive stochastic matrix powers](../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/tendsto-pow-apply.md)
- [Perron vectors for a primitive matrix](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)
- [Mixing implies ergodicity](../../ergodic-theory/mixing/ergodic.md)
- [The pointwise ergodic theorem](../../ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), E.56, pp. 168, 178–180 (length and quarter names); §6.1, Propositions 6.4–6.5; §12.3.3, Remark 12.23 and Theorem 12.24 (the one-sided maximum). The endpoint test specifies the domain of decoding; the maximum is a separate application to the resulting path image.
