# Pointwise superposition on real Lebesgue spaces

Let $\Omega\subseteq\mathbb R^n$ be bounded and Lebesgue measurable, let $1\le p,q<\infty$, and let $\varphi:\mathbb R\to\mathbb R$ be continuous with $|\varphi(s)|\le a+b|s|^{p/q}$ for some $a,b>0$ and all real $s$. The superposition (Nemytskii) operator $N_\varphi:L^p(\Omega)\to L^q(\Omega)$ is defined by

$$ (N_\varphi u)(x)=\varphi(u(x)) \quad\text{for almost every }x\in\Omega. $$

Both spaces use real-valued functions modulo almost-everywhere equality.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, §13.3, Example 13.13, (13.18), pp. 391–392](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=14), for the superposition map under the displayed growth condition.
- [Composition by a zero-preserving Lipschitz map in pinned Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L763-L772), with equal exponents; [pointwise composition on continuous functions in ATLAS](https://github.com/facebookresearch/atlas-lean/blob/f9e34da2475ade7d9ce7af74a1d17aef8d9713a4/MathlibExt/Analysis/PDE/SemilinearFlow/Interface.lean#L617-L625), on a different space.
