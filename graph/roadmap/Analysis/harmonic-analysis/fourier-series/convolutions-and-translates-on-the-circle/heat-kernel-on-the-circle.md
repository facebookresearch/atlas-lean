# Heat kernel on the circle

Fix a circumference $P>0$ and use arclength $x\in\mathbb R/P\mathbb Z$. For $t>0$, the circle heat kernel with diffusivity $1/2$, taken with respect to arclength rather than probability measure, is the function

$$
K_P(t,x)=\frac1P\sum_{k\in\mathbb Z}
    \exp\!\left(-\tfrac12 t\omega_k^2\right)e^{i\omega_k x},
    \qquad \omega_k=\frac{2\pi k}{P}.
$$

## Depends on

- [Fourier characters at a difference](../fej-r-kernel-and-fej-r-s-theorem/fourier-sub-eq.md)
- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/real-exponential-power-series.md)

## Proof depends on

- [Summable exp neg mul sq](../../../../NumberTheory/modular-forms-q-series/modular-forms/epstein-zeta-function-of-a-binary-form/summable-exp-neg-mul-sq.md)

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, Chapter 45, §45.5, printed pp. 965–966: arclength and inner-product conventions on p. 965 and the Fourier series defining the circular kernel on p. 966.
