# Radial exhaustions on the unit ball and on complex space

Let $n\ge 1$ and write $B=\{z\in\mathbb C^n:\|z\|<1\}$ for the Euclidean unit ball. The functions

$$z\longmapsto-\log(1-\|z\|^2)\quad(z\in B),\qquad z\longmapsto\|z\|^2\quad(z\in\mathbb C^n)$$

are continuous plurisubharmonic exhaustions of their respective domains. That is, each function is plurisubharmonic, and each of its strict real sublevel sets has compact closure in the given domain. In particular, both domains are Hartogs pseudoconvex.

For every relatively compact $K\subseteq\mathbb C^n$, its hull with respect to all plurisubharmonic functions on $\mathbb C^n$ is relatively compact. For nonempty $K$, the hull consists of the points $z$ satisfying $v(z)\le\sup_{w\in K}v(w)$ for every upper-semicontinuous $v:\mathbb C^n\to\mathbb R\cup\{-\infty\}$ whose restrictions to affine complex lines are subharmonic. The supremum is taken in the extended reals; the tests need not be continuous.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the norm and ball here are Euclidean.
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md): on the ball the logarithm is evaluated only at positive arguments.
- [Is Plurisubharmonic](../../../../AlgebraicGeometry/arakelov-geometry/adelic-metrics-and-heights/model-metrics-and-local-chern-currents/hermitian-local-chern-models/is-plurisubharmonic.md): for these continuous functions the submean condition is tested on each affine complex line.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): relative compactness means that the closure is compact and stays within the domain.
- [Least upper bound of a subset](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md): the hull comparisons use the supremum of the test function on the given set.

## Proof depends on

- [Integral of a Fourier character](../../../harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/integral-fourier.md): on the line circle $z=a+r e^{i\theta}b$, the cross terms in $\|z\|^2$ have frequencies $1$ and $-1$, hence normalized average zero. The average is $\|a\|^2+r^2\|b\|^2\ge\|a\|^2$. This proves the submean inequality for the squared norm and supplies the center-to-average comparison before Jensen is applied to the logarithm.
- [Jensen's inequality](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md): independent check of the line-submean condition for the logarithmic example: $x\mapsto-\log(1-x)$ is increasing and convex below $1$. On the compact interval of squared norms on a line disc it may be extended convexly to the real line by its endpoint tangents. Apply Jensen to the normalized circle average of the squared norm.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): positive strict sublevels are balls with compact closures, strictly inside the unit ball in the logarithmic case. Nonpositive strict sublevels are empty. Testing the whole-space hull with the squared norm bounds it by a ball whenever $K$ is relatively compact.

## Related topics

- [Pseudoconvex domains](is-pseudoconvex-domain.md): the linked formulation is by holomorphic hulls; the witnesses here are continuous plurisubharmonic exhaustions, and the displayed hull test uses plurisubharmonic functions.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=92), v4.5 (December 9, 2026), §2.5, Definition 2.5.3 and Examples 2.5.4–2.5.5, printed p. 92; [Definition 2.5.1, p. 90](https://www.jirka.org/scv/scv.pdf#page=90), for convexity relative to a family of test functions. Lebl gives the squared-norm hull argument and calls the plurisubharmonicity of the ball exhaustion a direct check; the circle-average verification here is independent. The full plurisubharmonic test class is defined in [§2.4, Definition 2.4.8, p. 84](https://www.jirka.org/scv/scv.pdf#page=84); the continuous line test linked above is used for the two explicit exhaustions.
- Pinned Mathlib gives [strict concavity of the real logarithm on the positive half-line](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/SpecificFunctions/Basic.lean#L66-L68).
