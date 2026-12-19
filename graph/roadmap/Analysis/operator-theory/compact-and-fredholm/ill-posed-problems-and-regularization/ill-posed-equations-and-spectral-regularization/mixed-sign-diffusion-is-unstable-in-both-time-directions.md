# Mixed-sign diffusion is unstable in both time directions

Set $D=\partial_x^2-\partial_y^2$ in two spatial variables. Consider the constant-coefficient Cauchy problem with prescribed data $u(x,y,0)=g(x,y)$. For $u_t=Du$ the problem is ill-posed both forward and backward in time. Replacing this equation by $u_t=iDu$ gives a Schrödinger evolution that is well-posed in both directions.

In the whole-plane $L^2$ formulation, the distinction is between an unbounded solution map on smooth data with compact frequency support at each fixed $t\ne0$, and a unitary solution map at every real $t$, respectively.

## Depends on

- [Hadamard well-posedness and ill-posedness of operator equations](hadamard-well-posed-operator-equation.md): continuous dependence on the data is necessary for well-posedness; violating it at zero suffices.
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): measure both the initial data and the fixed-time field in the square-integral norm on the plane.
- [Fourier multiplier on its maximal $L^2$ domain](../../../integral-and-multiplication/free-laplacian/fourier-multiplier-on-its-maximal-domain.md): the spatial evolution can be expressed by multiplication in angular-frequency coordinates.

## Proof depends on

- [Fourier realization of the negative Laplacian](../../../integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md): in each coordinate separately the second derivative contributes the negative square of the frequency. Thus the real growth rate is $q(\xi,\eta)=\eta^2-\xi^2$, and the time factor on compact frequency support is $e^{tq}$ or $e^{itq}$, respectively.
- [$L^2$ Fourier transforms as limits of integrals over balls](../../../../harmonic-analysis/time-frequency-representations/l2-fourier-transforms-as-limits-of-integrals-over-balls.md): by the Fourier isometry a unit-norm smooth frequency packet near $(0,N)$ grows without bound at fixed $t>0$; switch the two coordinates for $t<0$. In contrast $|e^{itq}|=1$, and changing $t$ to $-t$ yields the inverse multiplier.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=22), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.3.2, p. 12, discussion of (1.3.14) and the unnumbered mixed-sign Schrödinger equation after (1.3.15). Take zero forcing and lower-order terms and rescale the nonzero real time coefficient to one. Ivrii states the contrast in well-posedness; the normed-space formulation and frequency-packet proof specify it independently on $L^2(\mathbb R^2)$.
