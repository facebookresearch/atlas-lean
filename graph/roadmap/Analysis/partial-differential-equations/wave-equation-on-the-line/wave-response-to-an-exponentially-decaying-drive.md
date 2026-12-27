# Whole-line wave driven by an exponentially decaying cosine profile

Consider a wave of speed one on the real line. Its displacement $u(x,t)$ satisfies

$$
 u_{tt}(x,t)-u_{xx}(x,t)=e^{-t}\cos x\qquad(x\in\mathbb R,\ t>0),
 \qquad u(x,0)=u_t(x,0)=0\qquad(x\in\mathbb R).
$$

For $x\in\mathbb R$ and $t\ge0$, a solution is

$$
 u(x,t)=\cos x\int_0^t e^{-s}\sin(t-s)\,ds
       =\frac{\cos x}{2}\bigl(e^{-t}-\cos t+\sin t\bigr).
$$

## Depends on

- [Partial derivative](../../function-spaces/sobolev-embedding-theorem/partial-deriv.md)
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Duhamel's formula for the forced wave equation on the line](duhamel-s-formula-for-the-forced-wave-equation-on-the-line.md): gives the zero-data displacement for the forcing $e^{-t}\cos x$.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): integrating $\cos y$ over $[x-(t-s),x+(t-s)]$ gives the sine difference in the auxiliary wave; evaluating the time integral gives the displayed displacement.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§6.6, Example 6.25, p. 189](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=192) (source, auxiliary wave and explicit displacement); [equation (6.22), p. 186](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=189) (zero-data wave equation), [Example 6.24(1), p. 188](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=191) and [§6.2, Theorem 6.4, p. 169](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=172) (one-dimensional solution formula).
