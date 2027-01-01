# Where the golden fold keeps its mass

Let $r=(1+\sqrt5)/2$, $a=r^{-2}$ and $b=r^{-1}$. The map $G$ on $[0,1]$ rises as $rx$ up to $b$, then falls as $2-rx$. A length-distributed point can start near zero, yet the invariant density vanishes there. The turn at $b$ sends the orbit to 1, not to 0 as reduction modulo one would do.

## Expansion

- In order, write $J_U=U, J_V=V, J_W=W$ for the cells $U=[0,a)$, $V=[a,b)$ and $W=[b,1]$. Their images are $[0,b)$, $[b,1)$ and $[a,1]$. The boundary cycle is $a\mapsto b\mapsto1\mapsto a$. Every positive point eventually reaches the forward-invariant core $[a,1]$, whereas zero is fixed. Since $G^{-n}U=[0,ar^{-n})$, every invariant probability gives $U$ exactly its mass at zero.
- For initial length the three weights are $(a,b-a,a)$ and the transition rows are $(b,a,0),(0,0,1),(0,a,b)$. A finite word has mass its initial weight times the product of its transition probabilities: the forward map takes $J_i\cap G^{-1}J_j$ onto the target cell $J_j$ up to endpoints on each allowed edge, and its inverse there rescales length by $1/r$. An $(n+1)$-symbol cell has diameter at most $r^{-n}$. These are not stationary length statistics: $m(G^{-1}U)=a/r$.
- If the starting density relative to length is constant with values $(u,v,w)$ on the cells, the image density has values $(u,u+w,v+w)/r$ almost everywhere. This is the inverse-branch change of variables against bounded Borel tests. The normalised fixed density is $(0,1,r)/(b-a+ra)$; its **masses** are $(0,1,r^2)/(1+r^2)$.
- Under that probability, the core itinerary has the stationary two-state law with rows $(0,1)$ and $(a,b)$ on $V,W$. Actual names separate points by the diameter bound; the nested cylinders invert the coding modulo the endpoint orbits and their names for this law. The squared transition matrix is positive, so cylinder correlations factor in the limit by convergence of its powers, and cylinder approximation gives mixing. Any absolutely continuous invariant probability lives on the core, where it is dominated in the sense of absolute continuity by this ergodic probability; hence the two agree (the ergodic averages of interval indicators converge to the same constants almost everywhere under either law).
- The core law is the unique entropy maximiser on $[0,1]$. To see the bound even for a non-Markov invariant law, let $s$ be its mass at zero. After an observed $U$ only $U$ has positive conditional probability. On the core compare the next-symbol distribution after each finite history ending in $i$ with $P_{ij}=|J_j|/(r|J_i|)$ on allowed edges. Its entropy is at most the cross-entropy against that row. In the average the log-length terms cancel by stationarity, giving $(1-s)\ln r$. The shrinking generator computes the rate as the limit of the decreasing finite-history conditional entropies. For the core law each row comparison is an equality. Conversely, rate $\ln r$ forces $s=0$ and equality after every positive-mass history, hence the displayed rows and their unique stationary weights. This does not assert unique ergodicity.

The two lemmas below cover the interval structure of finite itinerary cells and transfer duality against continuous tests. The remaining proof steps concern endpoint conventions in the core coding, uniqueness of the absolutely continuous invariant probability, and the entropy comparison for arbitrary invariant laws.

## Depends on

- [A finite-state Markov chain with a specified transition matrix](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Stationary distributions](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)
- [Strong mixing](../../ergodic-theory/mixing/is-mixing.md)
- [Kolmogorov–Sinai entropy](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy.md)

## Proof depends on

- [Convergence of primitive stochastic matrix powers](../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/tendsto-pow-apply.md)
- [Finite forward generators](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy-eq-entropy-rel-of-is-strong-g.md)
- [Gibbs' inequality](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy-le-cross-entropy.md) and [its equality condition](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/cross-entropy-eq-shannon-entropy-iff.md) (use natural logarithms throughout).
- [Mixing implies ergodicity](../../ergodic-theory/mixing/ergodic.md)
- [The pointwise ergodic theorem](../../ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)
- [Finite itinerary cells of the golden fold are intervals](golden-fold-itinerary-intervals.md)
- [Transfer duality for the golden fold](golden-fold-transfer-duality.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), E.50, pp. 164–165, 171–174, for the cells, stationary chain and transfer operator; §6.1, Propositions 6.4–6.5, for the entropy and mixing tests. The comparison using the two core lengths bounds all invariant interval laws, including those charging the fixed point.
