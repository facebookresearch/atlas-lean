# Two invariant laws for a folded four-quarter map

Join the heights $0,1,1/2,1,0$ by straight lines at the successive quarter marks of $[0,1]$, and call the resulting map $F$. On the same four intervals there are two natural ways to weight a path. One uses how much length a branch sends to its neighbours; the other uses how many continuations the neighbours allow. They produce different invariant probabilities.

## Expansion

- Let $K_1,\ldots,K_4$ be the **closed** quarters in increasing order. Their slopes are $4,-2,2,-4$; an outer branch covers the whole interval and an inner branch covers $[1/2,1]$. Allow an edge when the image meets the target interior: the rows of the zero-one matrix $A$ are $1111,0011,0011,1111$. Along any allowed prefix $i_0\ldots i_n$, pulling $K_{i_n}$ back by the specified branches gives a nonempty closed interval of diameter at most $2^{-n}/4$.
- Intersecting successive prefix intervals gives a continuous map $p$ from the compact one-sided path space with $F p=p\sigma$. It is onto: recording the quarter on the right at each internal break (and quarter 4 at 1) gives an allowed name for every orbit. Since $A^2>0$ entrywise, every finite path extends to a periodic path; their images are dense periodic points. Each $F^n$, $n\ge1$, has only finitely many fixed points since it has finitely many affine pieces, all with absolute slope greater than one.
- Two different names of one point must first disagree at a visit to $1/4,1/2$ or $3/4$. At $1/2$ both $2333\ldots$ and $3333\ldots$ code the fixed point, and no other tail is allowed there. Each other internal break goes to $1$, then to the unique fixed name $111\ldots$ of 0. Thus the exceptional interval points and all their names form countable sets (finitely many preimages and finite prefix choices at each depth). The factor is invertible off them, not a homeomorphism.
- At eigenvalue 3 the right and left Perron vectors are proportional to $v=(2,1,1,2)$ and $l=(1,1,2,2)$. The Parry transitions $A_{ij}v_j/(3v_i)$ give masses $l_i v_i/\sum_j l_jv_j=(2,1,2,4)/9$ on the quarters. This path law is nonatomic (allowed word masses decay geometrically); the factor preserves its entropy $\ln3$ by the preceding inverse modulo zero. To test **every** invariant interval law, use the right-assigned itinerary above: it is a Borel section of $p$ commuting with the dynamics, so it takes that law isomorphically onto its image in the path space. Attaining $\ln3$ forces its itinerary law to be the unique symbolic maximiser, hence the interval law to be the Parry projection.
- For length-almost every target point, weighting the inverse branches instead sends a density with quarter values $(u,v,w,z)$ to $(s,s,s+t,s+t)$, where $s=(u+z)/4$ and $t=(v+w)/2$. The normalised fixed density is $(1,1,3,3)/2$, with masses $(1,1,3,3)/8$; length itself is not invariant. Under this law every cylinder has mass its initial quarter mass times the product of the inverse absolute slopes along its edges, by affine pullback between equal-length quarters. The resulting transition matrix has positive square, so its powers give mixing on cylinders and hence on Borel sets. This ergodic law is equivalent to length and is the unique absolutely continuous invariant probability: any such probability gives full mass to its typical points for interval indicators and thus has the same interval masses. The outer rows contribute $\ln4$, the inner rows $\ln2$, with total weight $1/2$ each: its entropy is $\tfrac32\ln2<\ln3$.

## Depends on

- [The one-sided shift](../../ergodic-theory/mixing/shift.md)
- [A finite-state Markov chain with a specified transition matrix](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Stationary distributions](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)
- [Isomorphism modulo null sets](../../ergodic-theory/kolmogorov-sinai-entropy/is-isomorphic-mod0.md)
- [Strong mixing](../../ergodic-theory/mixing/is-mixing.md)
- [Kolmogorov–Sinai entropy](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy.md)

## Proof depends on

- [Entropy under measured isomorphism](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy-eq-of-is-isomorphic-mod0.md)
- [Finite forward generators](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy-eq-entropy-rel-of-is-strong-g.md)
- [Perron vectors for a primitive matrix](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)
- [Convergence of primitive stochastic matrix powers](../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/tendsto-pow-apply.md)
- [Mixing implies ergodicity](../../ergodic-theory/mixing/ergodic.md)
- [The pointwise ergodic theorem](../../ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), E.98, pp. 374, 390–391 (closed branches and projected Parry masses); §12.3.3, Remark 12.23 and Theorem 12.24; §6.1, Propositions 6.4–6.5. The section of the factor and the inverse-slope calculation distinguish interval maximality from absolute continuity.
