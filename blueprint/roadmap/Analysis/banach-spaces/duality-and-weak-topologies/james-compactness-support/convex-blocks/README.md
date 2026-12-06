# Convex-block selection

Let \(p:V\to\mathbb R\) be sublinear on a real vector space. Let \((A_n)_{n\ge1}\) be decreasing nonempty convex subsets, let \(\beta_n>0\) with \(\sum_n\beta_n<\infty\), and suppose \(0<r<\inf_{a\in A_1}p(a)\). There are \(a_n\in A_n\) such that \(p(\sum_{i=1}^n\beta_i a_i)+\beta_{n+1}r<p(\sum_{i=1}^{n+1}\beta_i a_i)\) for every \(n\ge1\).

## Idea

Nearly minimizing choices on decreasing convex tails force finite weighted sums to gain a positive amount. Rapidly decreasing weights turn those gains into a continuous functional that cannot attain its supremum.

## Statements

- [Sublinear selection with increasing weighted partial sums](sublinear-convex-selection.md)
- [Successive secant slopes of a convex function increase](convex-secants.md)
- [Positive summable weights with vanishing relative tails](rapid-positive-weights.md)
- [Support function of a bounded set](bounded-set-support-function.md)
- [A support function is sublinear](support-function-sublinear.md)
- [A bounded-set support function is norm-continuous](support-function-lipschitz.md)
- [A support function is weak star lower semicontinuous](support-function-weak-star-lsc.md)
- [Triangular dual data from failure of weak compactness](noncompact-triangular-data.md)
- [Convex blocks with a cluster offset and positive support growth](cluster-offset-growing-blocks.md)
- [Support growth constructs a nonattaining functional](growing-blocks-nonattainment.md)

## Sources

- W. B. Moors, A Gentle Introduction to James’ Weak Compactness Theorem and Beyond, Methods of Functional Analysis and Topology 25 (2019), 35–83. [Source edition](https://mfat.imath.kiev.ua/article/2019/01/mfat_2019_01_1142.pdf). Lemmas 3.2–3.3 and their complete recursive proof
