# Instability of backward heat evolution for Schwartz data

On $\mathbb R$, take the backward heat equation $\partial_t u=-\partial_x^2u$. The initial data

$$
g_m(x)=e^{-x^2}e^{-m}\sin(mx),\qquad m=1,2,\ldots,
$$

converge to zero in the Schwartz space $\mathcal S(\mathbb R)$. They give a failure of continuous dependence in that space: at a common positive time, the corresponding solutions do not converge to zero in $\mathcal S(\mathbb R)$. Here the topology measures each derivative with each polynomial weight, using the seminorms $h\mapsto\sup_{x\in\mathbb R}|x^a h^{(b)}(x)|$ for nonnegative integers $a,b$.

## Depends on

- [Schwartz-class functions on the line](../../../../Physics/quantum-mechanics/particle-in-a-box-and-one-dimensional-models/schwartz-carrier.md)
- [Extended supremum norm on a set](../../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/sup-norm-on.md)
- [Instability of sine modes for the backward heat equation](unstable-sine-modes-for-the-backward-heat-equation.md): the unweighted initial data $e^{-m}\sin(mx)$.

## Proof depends on

- [The Gaussian is a Schwartz function](../../../distributions/schwartz-space/gaussian-mem-schwartz.md)

## Expansion

Attach the estimates for the evolution of the Gaussian-weighted data in the final observation of Hunter, §5.1.3, Example 5.6, p. 132.

## Sources

- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf), UC Davis, revised June 18, 2014, §5.1.3, Example 5.6, printed p. 132 (final sentence on multiplying the data by a Gaussian); §5.A, Definition 5.56 and equation (5.72), printed p. 166 (Schwartz convergence).

## Related topics

- [Hadamard well-posedness and ill-posedness of operator equations](hadamard-well-posed-operator-equation.md)
