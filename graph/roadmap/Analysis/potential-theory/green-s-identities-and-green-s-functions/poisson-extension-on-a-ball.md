# Poisson extension of continuous data on a Euclidean ball

Let $B=B(0,r)\subset\mathbb R^n$, $r>0$, and prescribe a continuous real-valued function $f$ on $\partial B$. With $K_B$ the Poisson kernel relative to surface measure $dS$, the function

$$
u(x)=\int_{\partial B}K_B(x,y)f(y)\,dS(y),\qquad x\in B,
$$

is harmonic in $B$ and satisfies $\lim_{x\to\xi,\,x\in B}u(x)=f(\xi)$ at every $\xi\in\partial B$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Green's function and Poisson kernel of a ball](green-and-poisson-kernels-of-a-ball.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)

## Proof depends on

- [Green's representation formula with the free-space kernel](representation-by-the-free-space-kernel.md)
- [Recovery from Dirichlet data and the Laplacian](dirichlet-green-representation.md)
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Derivative of the squared distance to a point](../../hilbert-spaces/derivatives-of-the-norm/fderiv-dist-sq-apply.md)
- [Laplacian of the squared norm](../maximum-principle-for-harmonic-functions/laplacian-norm-sq.md)
- [Euclidean Laplacian of a radial function](../fundamental-solutions-of-the-laplacian/laplacian-in-terms-of-the-radial-profile.md)
- [Heine–Borel theorem: compactness of closed bounded sets in a proper metric space](../../../Topology/metric-spaces/heine-borel.md)
- [Boundedness of continuous functions on compact spaces](../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md)
- [Dominated convergence along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Dirac measures on measurable sets](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md)
- [Portmanteau: the open-set criterion for weak convergence of probability measures](../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/portmanteau-converse-from-open-sets.md)

## Expansion

Attach the harmonicity of the integrated ball kernel in the interior and the unit-mass and concentration estimates for its boundary limit (Driver, proof of Theorem 43.32, pp. 924–925, referring back to the half-space argument on p. 921).

- Harmonicity of $K_B(\cdot,y)$ in $B$ for each $y\in\partial B$, with bounds on the first and second $x$-derivatives locally uniform in $x$ and uniform in $y$.
- The approximate identity property of $K_B(x,y)\,dS(y)$ on $\partial B$: nonnegativity, total mass one and concentration at each $\xi\in\partial B$ as $x\to\xi$ within $B$.

## Related topics

- [Dirichlet problem on a disc](../poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md) — harmonic extension on a planar disc.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego, June 9, 2003, §43.4, Theorem 43.32, equation (43.39), p. 923 (boundary term), and equation (43.41) with its proof, pp. 924–925, referring back to §43.3, p. 921; §43.5, Notation 43.35 and the harmonic extension preceding Proposition 43.36, p. 926.
