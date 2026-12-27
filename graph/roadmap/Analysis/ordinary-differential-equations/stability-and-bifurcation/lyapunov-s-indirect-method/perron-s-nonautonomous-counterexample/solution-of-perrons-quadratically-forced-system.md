# Solution of Perron’s quadratically forced system

All solutions of Perron’s full triangular system on $t>0$ have the form

$$
u(t)=c_1 e^{-\alpha t},\qquad
v(t)=e^{-2\alpha t+h(t)}\left(c_2+c_1^2\int_0^t e^{-h(s)}\,ds\right),\qquad c_1,c_2\in\mathbb R.
$$

The integral may start at zero because $e^{-s\sin(\log s)}$ tends to $1$ as $s\downarrow0$; the differential equation itself need not be evaluated there.

## Depends on

- [Perron’s triangular system](perrons-triangular-system.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Linear propagator and decay from a fixed time](linear-propagator-and-decay-from-a-fixed-time.md)
- [Variation of constants for time-varying linear systems](../../../linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md): after solving the first coordinate, insert its square as the forcing of the second scalar equation.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=113), AMS Graduate Studies in Mathematics 140, author’s preliminary version, §3.7, p. 102, displayed general solution of the nonlinear Perron example, following the principal matrix on p. 101.
