# Learnability can be undecidable: EMX learnability is independent of ZFC

Ben-David, Hrubeš, Moran, Shpilka and Yehudayoff showed that whether a simple estimating-the-maximum learning problem is learnable depends on the size of the continuum, and is therefore independent of ZFC.

**Theorem (Ben-David–Hrubeš–Moran–Shpilka–Yehudayoff, 2019).** Let $F^*$ be the family of indicator functions of finite subsets of $[0,1]$, and consider the estimating-the-maximum (EMX) problem: given an i.i.d. sample from an unknown finitely supported probability measure $P$ on $[0,1]$, output $h \in F^*$ with $\mathbb{E}_P h \ge \sup_{f \in F^*} \mathbb{E}_P f - \varepsilon$ with probability at least $1 - \delta$ (here the supremum equals $1$). Working in ZFC, $F^*$ is EMX-learnable (by a learner using a finite number of samples depending on $\varepsilon, \delta$) if and only if $2^{\aleph_0} < \aleph_\omega$. Consequently, if ZFC is consistent, then neither the EMX-learnability of $F^*$ nor its negation is provable in ZFC.

## Expansion

The authors introduce monotone compression schemes and prove that for classes closed under finite unions, EMX learnability with a fixed sample size is equivalent to the existence of a weak monotone compression scheme of bounded size. For $F^*$ such a compression scheme from $m+1$ points to $m$ points exists on a set of cardinality $\aleph_k$ exactly when $k < m$, by a combinatorial argument going back to Kuratowski's characterization of $\aleph_k$ via set mappings. Hence learnability holds iff the continuum is some $\aleph_k$ with $k$ finite, and Cohen forcing makes both $2^{\aleph_0} = \aleph_2$ and $2^{\aleph_0} = \aleph_{\omega+1}$ consistent.

Key unstated prerequisites needed before this node is ready for formalization:

- Monotone sample compression schemes and their equivalence with EMX learnability for union-closed classes.
- Kuratowski's free-set theorem characterizing the cardinals $\aleph_k$ by set mappings on $(k+1)$-tuples.

## Depends on

- [PAC learnability is Σ⁰₂-complete for a computable family](pac-learnability-is-sigma2-complete.md)

## Proof depends on

- [PAC learnability is Σ⁰₂-complete for a computable family](pac-learnability-is-sigma2-complete.md)
- [Moran-Yehudayoff: every class of finite VC dimension has a finite compression scheme](../../sample-compression-schemes/moran-yehudayoff-compression-theorem.md)

## Sources

- S. Ben-David, P. Hrubeš, S. Moran, A. Shpilka and A. Yehudayoff, "Learnability can be undecidable", Nature Machine Intelligence 1 (2019), 44–48, [doi:10.1038/s42256-018-0002-3](https://doi.org/10.1038/s42256-018-0002-3) (main theorem, stated in the abstract and introduction).
