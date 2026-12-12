# Sharp restricted isometry bound delta_2s < 1/sqrt(2) for l1 recovery

For $t \ge 4/3$, the restricted isometry condition $\delta_{tk} < \sqrt{(t-1)/t}$, in particular $\delta_{2k} < 1/\sqrt2$, guarantees exact and stable recovery of $k$-sparse vectors by $\ell_1$ minimization, and the constant cannot be improved in general.

Let $A \in \mathbb{R}^{n \times p}$ have restricted isometry constants $\delta_r$, let $x \in \mathbb{R}^p$, $y = Ax + z$ with $\|z\|_2 \le \varepsilon$, and let $\hat x$ be any minimizer of $\|u\|_1$ subject to $\|Au - y\|_2 \le \varepsilon$; write $x_{\max(k)}$ for $x$ with all but its $k$ largest-magnitude entries set to zero.

**Theorem (Cai-Zhang).** Let $t \ge 4/3$ with $tk$ an integer. If $\delta_{tk} < \sqrt{(t - 1)/t}$, then every such minimizer satisfies

$$
\|\hat x - x\|_2 \le C_1\varepsilon + C_2\frac{\|x - x_{\max(k)}\|_1}{\sqrt k},
$$

with $C_1, C_2$ depending only on $t$ and $\delta_{tk}$; in particular, with $\varepsilon = 0$ every $k$-sparse $x$ is the unique minimizer. For $t = 2$ this is $\delta_{2k} < 1/\sqrt2$, and the same holds for low-rank matrix recovery with the matrix RIP constant. Sharpness: for every $\eta > 0$ and all sufficiently large $k$ (with dimensions large enough, as in the source), there are matrices with $\delta_{tk} < \sqrt{(t-1)/t} + \eta$ for which some $k$-sparse vector is not recovered. Earlier conditions, for example Candes-Romberg-Tao's $\delta_{3k} + 3\delta_{4k} < 2$, imply $\delta_{2k} < 1/2$ by monotonicity and are therefore covered.

## Expansion

The proof represents the error on the tail as a convex combination of sparse vectors (the sparse representation of a polytope), which lets the RIP be applied with the optimal constant through a carefully weighted identity. The sharpness construction places a $k$-sparse vector and a competitor with equal $\ell_1$ norm in the null space of a matrix whose restricted isometry constant approaches the threshold, which requires large sparsity and dimension. A good expansion adds pages for the polytope representation lemma and the sharpness construction.

## Depends on

- [The restricted isometry property of order $s$ with constant $\delta$](../../../../../Analysis/approximation-theory/sparse-recovery-under-the-restricted-isometry-pr/has-rip.md)
- [Random subgaussian matrices satisfy the restricted isometry property](random-matrices-satisfy-rip.md)

## Proof depends on

- [Noiseless recovery, $\ell_2$ error](../../../../../Analysis/approximation-theory/sparse-recovery-under-the-restricted-isometry-pr/sqrt-sum-sq-sub-le-of-has-rip.md)
- [Exact recovery by nuclear norm minimization under restricted isometry](../../../../../Analysis/approximation-theory/low-rank-matrix-recovery/nuclear-norm-lt-of-is-restricted-isometr.md)

## Sources

- T. Tony Cai, Anru Zhang, *Sparse representation of a polytope and recovery of sparse signals and low-rank matrices*, IEEE Transactions on Information Theory 60(1) (2014), Theorems 1.1 and 2.1 (sufficiency for t >= 4/3) and the sharpness theorem for large k. <https://doi.org/10.1109/tit.2013.2288639>
