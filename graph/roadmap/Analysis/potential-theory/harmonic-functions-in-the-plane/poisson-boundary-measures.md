# Boundary measures and bounded harmonic functions on the disk

Let $D=\{z\in\mathbb C:|z|<1\}$, let $\sigma$ be the Lebesgue (arclength) measure on the unit circle $S^1$, of total mass $2\pi$, and let $P_z(\zeta)=(1-|z|^2)/|\zeta-z|^2$ for $z\in D$ and $\zeta\in S^1$ be the Poisson kernel. For a finite complex Borel measure $\mu$ on $S^1$ and $f\in L^1(S^1,\sigma;\mathbb C)$, put

$$P\mu(z)=\int_{S^1}P_z(\zeta)\,d\mu(\zeta),\qquad Pf(z)=\frac1{2\pi}\int_{S^1}P_z(\zeta)\,f(\zeta)\,d\sigma(\zeta).$$

The map $\mu\mapsto P\mu$ is a linear isomorphism from the space of finite complex Borel measures on $S^1$ onto the space of harmonic functions $h$ on $D$ such that

$$\sup_{0\le r<1}\int_{S^1}|h(r\zeta)|\,d\sigma(\zeta)<+\infty,$$

and it induces an affine bijection from the finite positive Borel measures on $S^1$ onto the nonnegative harmonic functions on $D$. The map $f\mapsto Pf$ is an isometric linear isomorphism from $L^\infty(S^1,\sigma)$ onto the space of bounded harmonic functions on $D$ with the supremum norm. For every $f\in L^1(S^1,\sigma;\mathbb C)$, $Pf(r\zeta)\to f(\zeta)$ as $r\to1^-$ for almost every $\zeta\in S^1$; consequently every bounded harmonic function on $D$ is the Poisson integral of its almost-everywhere radial limit.

## Depends on

- [The open unit disk](../../complex-analysis/geometric-function-theory/riemann-mapping-theorem/unit-disk.md)
- [The spaces of almost-everywhere classes, including the essential-supremum norm](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Poisson integral on a disc for real data](../poisson-integral-formula-on-a-disc/poisson-integral.md)

## Proof depends on

- [Boundary maximum for harmonic functions](../maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md)
- [Weak-star compactness of polars](../../banach-spaces/duality-and-weak-topologies/banach-alaoglu-theorem/banach-alaoglu-bourbaki.md); for subsequences the predual $C(S^1)$ is separable.
- [Complex Riesz representation on a compact space](../../../MeasureTheory/integration/compact-riesz-representations/complex-integral-equiv.md)
- [Continuous Dirichlet problem on a disc](../poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md)
- [The Poisson kernel has average one](../poisson-integral-formula-on-a-disc/circle-average-poisson-kernel.md)

## Sources

- The [sequential compactness theorem in pinned Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/WeakDual.lean#L369) supplies the sequential version of weak-star compactness for a separable predual.

The radial limit used here is Paulin’s harmonic version of Fatou’s theorem; the [bounded holomorphic radial-limit theorem](../../complex-analysis/analytic-function-spaces/fatou-radial-limit.md) alone does not imply it.

- Frédéric Paulin, *Compléments de théorie spectrale et d’analyse harmonique*, 2018–2019, [§2.2, formulas (20)–(23), pp. 88–90](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=88); [Théorème 2.13 and proof, pp. 103–104](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=103), for finite complex and positive measures; [Théorèmes 2.15–2.16, pp. 106–107](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=106), for bounded harmonic functions and radial limits. The measure integral is unscaled; the density integral uses $d\sigma/(2\pi)$.
