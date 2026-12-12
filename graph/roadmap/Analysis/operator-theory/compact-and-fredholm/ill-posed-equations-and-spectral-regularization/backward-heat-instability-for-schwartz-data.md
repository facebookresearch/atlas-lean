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

Attach the initial Schwartz-seminorm bounds and the instability estimates for Gaussian-weighted data; both estimates for this sequence are proved here. Hunter, §5.1.3, Example 5.6, p. 132; §5.A, (5.72), p. 166.

## Sources

- John K. Hunter, *Notes on Partial Differential Equations*, UC Davis, revised June 18, 2014, §5.1.3, Example 5.6, p. 132; §5.A, Definition 5.56 and (5.72), p. 166. For the weighted derivative seminorms see G. Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=199), §7.1, (7.2), p. 187; for the heat multiplier see V. Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=208), §5.3.1, (5.3.5) and Remark 5.3.1, p. 198. The Gaussian-weighted counterexample in this topology is proved here.

## Related topics

- [Hadamard well-posedness and ill-posedness of operator equations](hadamard-well-posed-operator-equation.md)
