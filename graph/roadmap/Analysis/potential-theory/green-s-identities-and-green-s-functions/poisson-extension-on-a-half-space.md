# Poisson extension of bounded continuous data on a half-space

Let $H=\mathbb R^{n-1}\times(0,\infty)$ and let $f:\partial H\to\mathbb R$ be bounded and continuous. Using the Poisson kernel $K_H$ and surface measure $dS$ on $\partial H$, set

$$
u(x)=\int_{\partial H}K_H(x,y)f(y)\,dS(y),\qquad x\in H.
$$

Then $u$ is harmonic in $H$. As $t\downarrow0$, the functions $x'\mapsto u(x',t)$ converge to $x'\mapsto f(x',0)$ uniformly on each compact subset of $\mathbb R^{n-1}$.

## Depends on

- [Green's function and Poisson kernel of a half-space](green-and-poisson-kernels-of-a-half-space.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Surface measure on the boundary](../../../Biology/biophysics/active-matter-and-continuum-mechanics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bounded functions](../../partial-differential-equations/singularity-formation-for-the-euler-equations/is-bounded-fun.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)
- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Uniform limits of continuous functions are continuous](../../../Topology/uniform-spaces/uniform-limit-theorem.md) — uniform convergence along a filter, here restricted to each compact set.

## Proof depends on

- [Representation formula with a harmonic correction](representation-with-a-harmonic-correction.md)
- [Monotone convergence theorem](../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)

## Expansion

Attach harmonicity in the interior variable after normal differentiation and integration against bounded data, unit mass of the half-space kernel (Driver, pp. 919–921), and convergence on compact sets for the approximate identity (Theorem 42.13(3), p. 889).

## Related topics

- [Decay of bounded harmonic extensions of Schwartz data in a half-space](../harmonic-extension-to-a-half-space/exists-abs-le-inv-one-add-abs-of-harmoni.md) — decay for Schwartz boundary data in a three-dimensional half-space.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego, June 9, 2003, §43.3, proof of Theorem 43.31, normalization on pp. 919–920 and harmonic extension and boundary convergence at equation (43.36), p. 921; §42.1, Theorem 42.13(3), p. 889.
