# Real continuous functionals extend to scalar-linear functionals

Let \(K\) be an \(\mathrm{RCLike}\) field and \(E\) a seminormed space over both \(K\) and \(\mathbb R\), with a compatible scalar tower. Taking the real part of a continuous \(K\)-linear functional gives the inverse of a real-linear isometric equivalence \(E^*_{\mathbb R}\simeq E^*_K\). For \(K=\mathbb C\), the forward map sends \(g\) to \(x\mapsto g(x)-i\,g(ix)\).

## Sources

- W. B. Moors, A Gentle Introduction to James’ Weak Compactness Theorem and Beyond, Methods of Functional Analysis and Topology 25 (2019), 35–83. [Source edition](https://mfat.imath.kiev.ua/article/2019/01/mfat_2019_01_1142.pdf). §2.4, background on duality over the reals; the scalar-extension equivalence is given by `StrongDual.extendRCLikeₗᵢ` below.
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [StrongDual.extendRCLikeₗᵢ](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/RCLike/Extend.lean#L94).
