# Instability of backward heat evolution for Schwartz data

On $\mathbb R$, take the backward heat equation $\partial_t u=-\partial_x^2u$. The initial data

$$
g_m(x)=e^{-x^2}e^{-m}\sin(mx),\qquad m=1,2,\ldots,
$$

converge to zero in the Schwartz space $\mathcal S(\mathbb R)$ and give an example of loss of continuous dependence on the initial data in that space. Convergence in $\mathcal S(\mathbb R)$ means convergence in every seminorm $h\mapsto\sup_{x\in\mathbb R}|x^a h^{(b)}(x)|$, for nonnegative integers $a,b$.

## Depends on

- [Schwartz functions and their seminorm topology](../../../../distributions/tempered-distributions/definitions-and-examples/schwartz-space.md)
- [Schwartz-class functions on the line](../../../../../Physics/quantum-mechanics/particle-in-a-box-and-one-dimensional-models/schwartz-carrier.md)
- [Extended supremum norm on a set](../../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md)
- [The Gaussian is a Schwartz function](../../../../distributions/schwartz-space/gaussian-mem-schwartz.md): the factor $x\mapsto e^{-x^2}$ on the line.

## Proof depends on

- [Uniform decay of the initial sine data in every derivative order](uniform-decay-of-sine-data.md): for the weighted Leibniz estimates at time zero.
- [The Gaussian is a Schwartz function](../../../../distributions/schwartz-space/gaussian-mem-schwartz.md)
- [Fourier transform on the Schwartz space](../../../../harmonic-analysis/fourier-transform/fourier-transform-clm.md)
- [Fourier transform of a Gaussian on a real inner product space](../../../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)
- [Modulation rule for the Fourier transform](../../../../control-theory/transfer-functions-and-feedback/signals-and-linear-systems/fourier-modulation.md)
- [The extended $L^p$ seminorm of a function](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-seminorms-and-their-comparison/the-extended-lp-seminorm-of-a-function.md)
- [Fourier inversion formula](../../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)

## Expansion

Bound the initial Schwartz seminorms using the product rule. Separately construct solutions for the Gaussian-weighted data, specify their time interval and prove the positive-time instability estimate for those solutions. Hunter, §5.1.3, Example 5.6, p. 132; §5.A, (5.72), p. 166.

For the data $g_m$, the positive-time gaps are:

- existence and uniqueness of solutions on a common interval $[0,T]$, $T>0$, in the class of $C^1$ curves with values in $\mathcal S(\mathbb R)$;
- failure of convergence to zero in one fixed Schwartz seminorm at some fixed $t\in(0,T]$.

## Sources

- John K. Hunter, *Notes on Partial Differential Equations*, UC Davis, revised June 18, 2014, §5.1.3, Example 5.6, p. 132; §5.A, Definition 5.56 and (5.72), p. 166. For the weighted derivative seminorms see G. Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=199), §7.1, (7.2), p. 187; for the heat multiplier see V. Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=208), §5.3.1, (5.3.5) and Remark 5.3.1, p. 198.

## Related topics

- [Hadamard well-posedness and ill-posedness of operator equations](hadamard-well-posed-operator-equation.md)
