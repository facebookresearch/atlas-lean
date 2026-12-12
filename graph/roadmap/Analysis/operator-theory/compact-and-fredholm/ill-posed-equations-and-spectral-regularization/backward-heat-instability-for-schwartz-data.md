# Instability of backward heat evolution for Schwartz data

On $\mathbb R$, take the backward heat equation $\partial_t u=-\partial_x^2u$. The initial data

$$
g_m(x)=e^{-x^2}e^{-m}\sin(mx),\qquad m=1,2,\ldots,
$$

converge to zero in the Schwartz space $\mathcal S(\mathbb R)$ and give an example of loss of continuous dependence on the initial data in that space. Convergence in $\mathcal S(\mathbb R)$ means convergence in every seminorm $h\mapsto\sup_{x\in\mathbb R}|x^a h^{(b)}(x)|$, for nonnegative integers $a,b$.

## Depends on

- [Schwartz-class functions on the line](../../../../Physics/quantum-mechanics/particle-in-a-box-and-one-dimensional-models/schwartz-carrier.md)
- [Extended supremum norm on a set](../../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/sup-norm-on.md)
- [The Gaussian is a Schwartz function](../../../distributions/schwartz-space/gaussian-mem-schwartz.md): the factor $x\mapsto e^{-x^2}$ on the line.
- [Instability of sine modes for the backward heat equation](unstable-sine-modes-for-the-backward-heat-equation.md): the unweighted initial data $e^{-m}\sin(mx)$.

## Proof depends on

- [The Gaussian is a Schwartz function](../../../distributions/schwartz-space/gaussian-mem-schwartz.md)

## Expansion

Attach the initial Schwartz-seminorm bounds and the instability estimates for the Gaussian-weighted data in Hunter’s Example 5.6 (§5.1.3, p. 132; seminorms in §5.A, (5.72), p. 166).

## Sources

- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf), UC Davis, revised June 18, 2014, §5.1.3, Example 5.6, printed p. 132 (final sentence on multiplying the data by a Gaussian); §5.A, Definition 5.56 and equation (5.72), printed p. 166 (Schwartz convergence).

## Related topics

- [Hadamard well-posedness and ill-posedness of operator equations](hadamard-well-posed-operator-equation.md)
