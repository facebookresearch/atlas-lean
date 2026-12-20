# Join-size estimation from shared-sign AMS sketches

Let $R$ and $S$ be finite [bag relations](../../../databases/bags-and-nulls/bag-relations-and-bag-relational-algebra.md)
with values in an arbitrary set $D$. Their finite attribute sets $U$ and $V$ satisfy
$U \cap V = \{a\}$, and equality of attributes is decidable. For each $i \in D$, let $f_i$
and $g_i$ count the rows of $R$ and $S$ with value $i$ at $a$, including multiplicities.

On a probability space $(\Omega, \mu)$, let $(s_i)_{i \in D}$ be pairwise independent
measurable signs, each taking values in $\{-1,1\}$ with mean zero (both signs equally likely).
Use the **same** signs in the two [sketches](ams-sketch.md). Their product is an unbiased
estimator of the [size](total-multiplicity.md) of the natural join, counting multiplicities:

$$
\mathbb{E}_\mu\!\left[
  \left(\sum_{i \in \operatorname{supp}(f)} f_i s_i\right)
  \left(\sum_{j \in \operatorname{supp}(g)} g_j s_j\right)
\right] = \lvert R \bowtie_a S \rvert.
$$

Each sum runs over the finitely many keys with nonzero count in its bag. If either bag is
empty, both sides are zero. Pairwise independence is used only to obtain
$\mathbb{E}_\mu[s_i s_j] = 0$ for $i \ne j$.

For the join size in terms of the key counts, see the
[one-key join formula](total-multiplicity-join-eq-sum-key-count.md) and, when the second bag
is a renamed copy of the first, the [self-join formula for $F_2$](total-multiplicity-self-join-eq-sum-key.md).
For four-wise independent signs on a finite alphabet, see the
[unbiasedness of the AMS second-moment sketch](integral-sketch-sq.md),
its [variance bound](variance-sketch-sq-le.md) and the
[median-of-means estimate](measure-real-ams-estimate-le.md).

## Sources

- Tracking Join and Self-Join Sizes in Limited Storage (Alon, Gibbons, Matias, Szegedy), J. Comput. System Sci. 64(3) 2002, author copy, Section 4.3, Lemma 4.4(1) and its proof (stated for four-wise independent signs; the proof uses only $\mathbb{E}[s_i s_j] = 0$ for $i \ne j$) (not read; unverified). <http://theory.stanford.edu/~matias/papers/tracking_jcss.pdf>
- The Space Complexity of Approximating the Frequency Moments (Alon, Matias, Szegedy) — JCSS 58 (1999) / STOC 1996, Theorem 2.2 and its proof (the second-moment sketch) (not read; unverified). <https://web.math.princeton.edu/~nalon/PDFS/amsz4.pdf>
