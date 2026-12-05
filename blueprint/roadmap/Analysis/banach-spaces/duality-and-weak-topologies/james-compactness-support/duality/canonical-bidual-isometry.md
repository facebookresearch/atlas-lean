# The canonical bidual map preserves norms

Let \(K\) be an \(\mathrm{RCLike}\) field (the real/complex scalar structure) and \(E\) a seminormed \(K\)-space. The canonical bidual map \(J:E\to E^{**}\) is a linear isometry: \(\lVert J(x)\rVert=\lVert x\rVert\) for every \(x\in E\). In particular, \(J\) is injective if \(E\) is normed.

## Sources

- W. B. Moors, A Gentle Introduction to James’ Weak Compactness Theorem and Beyond, Methods of Functional Analysis and Topology 25 (2019), 35–83. [Source edition](https://mfat.imath.kiev.ua/article/2019/01/mfat_2019_01_1142.pdf). §2.4; Mathlib inclusionInDoubleDualLi and its norm_map proof
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [NormedSpace.inclusionInDoubleDualLi](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/DoubleDual.lean#L87).
