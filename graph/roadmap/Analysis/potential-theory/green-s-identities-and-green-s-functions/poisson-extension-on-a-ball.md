# Poisson extension of continuous data on a Euclidean ball

Let $B=B(0,r)\subset\mathbb R^n$, $r>0$, and prescribe a continuous real-valued function $f$ on $\partial B$. With $K_B$ the Poisson kernel relative to surface measure $dS$, the function

$$
u(x)=\int_{\partial B}K_B(x,y)f(y)\,dS(y),\qquad x\in B,
$$

is harmonic in $B$ and satisfies $\lim_{x\to\xi,\,x\in B}u(x)=f(\xi)$ at every $\xi\in\partial B$.

## Depends on

- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Green's function and Poisson kernel of a ball](green-and-poisson-kernels-of-a-ball.md)
- [Surface measure on the boundary](../../../Biology/biophysics/active-matter-and-continuum-mechanics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)

## Proof depends on

- [Green's representation formula with the free-space kernel](representation-by-the-free-space-kernel.md)
- [Recovery from Dirichlet data and the Laplacian](dirichlet-green-representation.md)
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)

## Expansion

Attach the harmonicity of the integrated ball kernel in the interior and the unit-mass and concentration estimates for its boundary limit (Driver, proof of Theorem 43.32, pp. 924–925, referring back to the half-space argument on p. 921).

## Related topics

- [Dirichlet problem on a disc](../poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md) — harmonic extension on a planar disc.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego, June 9, 2003, §43.4, Theorem 43.32, equation (43.39), p. 923 (boundary term), and equation (43.41) with its proof, pp. 924–925, referring back to §43.3, p. 921; §43.5, Notation 43.35 and the harmonic extension preceding Proposition 43.36, p. 926.
