# Sublinear selection with increasing weighted partial sums

Let \(p\):\(V\)→\(\mathbb{R}\) be sublinear on a real vector space. Let \(A_{n}\) be decreasing nonempty convex subsets, \(\beta_{n}\)>0 with sum \(\beta_{n}\) finite, and \(r\)>0 with \(r\)<\(\inf_{a\in A_{1}}\)\(p(a)\). There are \(a_{n}\)∈\(A_{n}\) such that \(p(\sum_{i\le n} \\beta_{i} a_{i})\)+\(\beta_{n+1}\) \(r\) < \(p(\sum_{i\le n+1} \\beta_{i} a_{i})\) for every \(n\)≥1.

## Proof outline

Choose a near-minimizer at each stage. Convex secant monotonicity transfers the previous strict lower gap to the next stage. Sublinearity bounds the relevant infima below and supplies the initial homogeneous gap.

## Depends on

- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)
- [Module over a semiring](../../../../../Algebra/modules/module.md)

## Proof depends on

- [Successive secant slopes of a convex function increase](convex-secants.md)

## Sources

- W. B. Moors, A Gentle Introduction to James’ Weak Compactness Theorem and Beyond, Methods of Functional Analysis and Topology 25 (2019), 35–83. [Source edition](https://mfat.imath.kiev.ua/article/2019/01/mfat_2019_01_1142.pdf). Lemmas3.2–3.3 and their complete recursive proof
