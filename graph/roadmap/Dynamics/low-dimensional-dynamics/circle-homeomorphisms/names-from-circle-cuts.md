# How many names can circle cuts distinguish?

Let $f$ be **any** homeomorphism of $\mathbb T=\mathbb R/\mathbb Z$ and let $\mu$ be an invariant Borel probability. Label each of finitely many cut points separately, and give a label to each intervening open arc. The name of $x$ of length $n$ records the labels of $x,f(x),\ldots,f^{n-1}(x)$. A cut point need not be negligible for $\mu$.

## Expansion

- For $b\ge 1$ distinct cuts and $n\ge 1$, the union of the preimages of the cut set under $f^i$ for $0\le i<n$ has $s$ distinct points with $1\le s\le bn$. These points give $s$ singleton cells and $s$ complementary gaps. At each observation time the image of a gap is connected and avoids every original cut, so the name is constant on that gap. This gives at most $2bn$ nonempty names in either orientation. Merging labels in a coarsening cannot increase the count.
- For the cut partition or any coarsening $P$, apply Gibbs’ inequality to the positive-weight names to bound the entropy of the length-$n$ join by $\log(2bn)$. Dividing by $n$ and taking the limit gives $h_\mu(f,P)=0$. Only zero weights are omitted; a singleton of positive mass contributes to the entropy.
- For each integer $k\ge 0$, let $D_k$ consist of the singleton cuts $j2^{-k}\bmod 1$ for $0\le j<2^k$ and their complementary arcs. These partitions refine one another and generate the Borel sigma-algebra: every point of an open set lies in a dyadic cell contained in that set at a sufficiently fine level. The unions of cells at finite levels form a generating algebra, so every Borel atom of a finite partition $Q$ can be approximated in measure by such a union. The refinement result gives $H_\mu(Q\mid D_k)\to 0$. For a partition measurable in the completion, choose a Borel partition with the same cells modulo null sets. Invariance preserves nullity under every iterate preimage, so this replacement changes neither the conditional entropies nor the partition rates.
- Apply Rokhlin’s inequality with $P=D_k$. The zero dyadic rates and the conditional-entropy limit give $h_\mu(f,Q)=0$ for each finite $Q$. The supremum over $Q$ gives $h_\mu(f)=0$ for every invariant Borel probability, including atomic ones. The remaining topological step uses the compact-space variational bound $h_{\rm top}(f)\le\sup_\mu h_\mu(f)$, with the supremum over invariant Borel probabilities, to deduce $h_{\rm top}(f)=0$. No single partition is required to generate the sigma-algebra under iteration.

## Depends on

- [Dynamical refinement of a partition](../../ergodic-theory/kolmogorov-sinai-entropy/iterate-join.md)
- [Entropy of a finite partition](../../ergodic-theory/kolmogorov-sinai-entropy/partition-entropy.md)
- [Entropy relative to a partition](../../ergodic-theory/kolmogorov-sinai-entropy/entropy-rel.md)
- [Kolmogorov–Sinai entropy](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy.md)
- [Conditional entropy of a finite joint law](../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/finite-conditional-entropy.md), applied to the two partition labels with natural logarithms (multiply the value in bits by $\log 2$).
- [Topological entropy](../../topological-symbolic-dynamics/topological-entropy/topological-entropy.md)

## Proof depends on


- [Gibbs' inequality](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy-le-cross-entropy.md): compare the name law with the uniform law on its $r$ positive-weight names. The cross-entropy is $\log_2 r$ bits, or $\log r$ nats.
- [Approximation in measure by a generating algebra](generating-algebra-measure-approximation.md)
- [Conditional entropy vanishes along refining generating partitions](refining-partitions-conditional-entropy.md)
- [Rokhlin’s inequality for partition entropy rates](rokhlin-partition-rate-inequality.md)

## Sources

- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), Orsay M2, 2026–27, E.33, p. 139. The solution on pp. 140–141 treats Haar rotations only. For the general case the cut count above combines with Proposition 5.3(4), pp. 128–129, and the small-mesh criterion following Proposition 5.7, p. 133. Theorem 12.11, p. 338, gives the variational principle.
- Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), Proposition 9.7 and Lemma 9.8, pp. 87–88 (exhaustion of information and approximation in measure).
