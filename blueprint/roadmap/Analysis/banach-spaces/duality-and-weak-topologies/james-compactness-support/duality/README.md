# Normed duality and the bidual embedding

For a nontrivially normed field \(K\) and a seminormed \(K\)-space \(E\), the canonical map \(J:E\to E^{**}\) to the double strong dual is the continuous \(K\)-linear map given by \(J(x)(f)=f(x)\) for every \(x\in E\) and \(f\in E^*\).

## Idea

Evaluation records every continuous linear probe of a vector. The norm and weak-topology facts let compactness questions be transported to the bidual, while the scalar comparisons explain the real and complex conventions.

## Statements

- [The canonical bidual map](canonical-bidual-map.md)
- [The weak topology from continuous linear functionals](weak-topology.md)
- [The canonical bidual map preserves norms](canonical-bidual-isometry.md)
- [The bidual map is a weak topological embedding](canonical-bidual-weak-embedding.md)
- [Bidual containment gives weak compactness of a closure](bidual-containment-compactness.md)
- [Real continuous functionals extend to scalar-linear functionals](real-dual-extension.md)
- [Realification preserves weak topology](realification-weak-topology.md)
- [The continuous dual of a normed space is Banach](continuous-dual-completeness.md)

## Sources

- W. B. Moors, A Gentle Introduction to James’ Weak Compactness Theorem and Beyond, Methods of Functional Analysis and Topology 25 (2019), 35–83. [Source edition](https://mfat.imath.kiev.ua/article/2019/01/mfat_2019_01_1142.pdf). §2.4, canonical inclusion; Mathlib DoubleDual lines 58–74
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [NormedSpace.inclusionInDoubleDual](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/DoubleDual.lean#L58).
