# Strong maximum principle for continuous subharmonic functions in Euclidean space

Let $\Omega\subset\mathbb R^n$ be open and connected, $n\ge1$, and let $u:\Omega\to\mathbb R$ be continuous. Suppose $u$ is subharmonic in the following sense: for each $x\in\Omega$ and all sufficiently small $r>0$ with $\overline B(x,r)\subset\Omega$,

$$
 u(x)\le \frac{1}{\sigma(\partial B(x,r))}\int_{\partial B(x,r)}u(y)\,d\sigma(y),
$$

where $\sigma$ is surface measure on the sphere. If there exists $x_0\in\Omega$ such that $u(x)\le u(x_0)$ for every $x\in\Omega$, then $u(x)=u(x_0)$ throughout $\Omega$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Surface measure on the boundary](../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md): use the boundary of the ball of radius $r$; divide by its area to form the average.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): a point of a sphere below the maximum has a relatively open neighbourhood below it, and the maximum level set is closed in the domain.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): once the nonempty maximum level set is also open, it must be the whole domain.

## Expansion

Attach positivity of surface measure on nonempty relatively open parts of each sphere, giving the strict inequality for its average in Driver’s proof of Theorem 43.23, p. 913.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part II](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=134), UC San Diego lecture notes, June 9, 2003, §43.1, Definition 43.19, p. 910, and Theorem 43.23 with its proof, p. 913.

## Related topics

- [Strong maximum principle, local form](../../subharmonic-functions/exists-ball-eq-of-is-max-on.md): the ball conclusion for a continuous subharmonic function on a planar open set.
- [Strong maximum principle for harmonic functions](../eq-on-closure-of-is-max-on-harmonic-on-n.md): the harmonic case on a bounded domain with continuity on its closure.
