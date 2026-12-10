# How many names can circle cuts distinguish?

Let $f$ be **any** homeomorphism of $\mathbb T=\mathbb R/\mathbb Z$ and let $\mu$ be an invariant Borel probability. Label each of finitely many cut points separately, and give a label to each intervening open arc. The name of $x$ of length $n$ records the labels of $x,f(x),\ldots,f^{n-1}(x)$. A cut point need not be negligible for $\mu$.

## Expansion

- Given $b\ge1$ distinct cuts and $n\ge1$, there are at most $2bn$ nonempty names, also after any coarsening of the cut partition. Pulling the cuts back at times $0,\ldots,n-1$ gives $s\le bn$ distinct points. There are $s$ singleton cells and $s$ complementary gaps. At each observation time a gap has connected image missing all original cuts, so its name is constant. The argument does not require preservation of orientation.
- For a cut partition or a coarsening $P$, the Shannon entropy of the length-$n$ join is at most $\log(2bn)$: its probability vector has at most that many positive entries. Consequently $h_\mu(f,P)=0$. This discards zero weights, not all singleton cells.
- For $D_k$ the partition at all multiples of $2^{-k}$ in $\mathbb T$, including their singleton cells, every finite measurable partition $Q$ satisfies $H_\mu(Q\mid D_k)\to0$. The refining dyadic algebras generate the Borel sets, so unions of their cells approximate every atom in measure. Completion does not change this calculation: take Borel representatives modulo null sets, whose preimages under iterates still agree modulo null sets.
- For every such $Q$, the partition-rate inequality $h_\mu(f,Q)\le h_\mu(f,D_k)+H_\mu(Q\mid D_k)$ gives zero after taking $k\to\infty$. Taking the supremum over $Q$ gives $h_\mu(f)=0$ for every invariant probability, including atomic ones. On the compact circle the variational principle then gives $h_{\rm top}(f)=0$. Neither argument requires one fixed partition to generate all observations under iteration.

## Depends on

- [Dynamical refinement of a partition](../../ergodic-theory/kolmogorov-sinai-entropy/iterate-join.md)
- [Entropy of a finite partition](../../ergodic-theory/kolmogorov-sinai-entropy/partition-entropy.md)
- [Entropy relative to a partition](../../ergodic-theory/kolmogorov-sinai-entropy/entropy-rel.md)
- [Kolmogorov–Sinai entropy](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy.md)
- [Conditional entropy of a finite joint law](../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/finite-conditional-entropy.md), applied to the two partition labels with natural logarithms (multiply the value in bits by $\log 2$).
- [Topological entropy](../../topological-symbolic-dynamics/topological-entropy/topological-entropy.md)

## Proof depends on

- [Gibbs' inequality](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy-le-cross-entropy.md): compare the name law with the uniform law on its $r$ positive-weight names. The cross-entropy is $\log_2 r$ bits, or $\log r$ nats.

## Sources

- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), Orsay M2, 2026–27, E.33, p. 139. The solution on pp. 140–141 treats Haar rotations only. For the general case the cut count above combines with Proposition 5.3(4), pp. 128–129, and the small-mesh criterion following Proposition 5.7, p. 133. Theorem 12.11, p. 338, gives the variational principle.
- Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), Proposition 9.7 and Lemma 9.8, pp. 87–88 (exhaustion of information and approximation in measure).
