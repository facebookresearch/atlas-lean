# Finite-order regularity of the wave on the line

Let $k\ge1$ be an integer. For the unit-speed wave equation $u_{tt}=u_{xx}$ on the line, prescribe real initial displacement $g\in C^k(\mathbb R)$ and velocity $h\in C^{k-1}(\mathbb R)$. The function $u$ given by the whole-line d'Alembert formula for these data satisfies

$$
 u\in C^k\bigl(\mathbb R\times(0,\infty)\bigr).
$$

This means joint continuity of the space and time derivatives through total order $k$. For $k=1$ the formula defines a $C^1$ function; it makes no claim of classical second derivatives under just those assumptions. These data do not guarantee any gain to the next continuous derivative at positive times.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative](../../../../function-spaces/sobolev-embedding-theorem/partial-deriv.md)

## Proof depends on

- [Derivative of an interval integral at the upper endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): take $H(s)=\int_0^s h(y)\,dy$. Since $H'=h\in C^{k-1}$, this primitive is $C^k$, with no integrability condition at infinity.
- [Composition of continuously differentiable maps on sets](../../../../calculus-in-normed-spaces/smooth-maps/composition-on-sets.md): the two affine maps $(x,t)\mapsto x\pm t$ are smooth. Composing the $C^k$ profiles $(g+H)/2$ and $(g-H)/2$ with them and adding gives joint $C^k$ regularity.

## Expansion

Attach the whole-line d’Alembert profile expression in §6.2, p. 169, used for the function in Remark 6.5(5), p. 170; when $k=1$ it is the expression itself, not the $C^2$ classical-solution theorem, whose regularity is asserted.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§6.2, Remark 6.5(5), p. 170](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=173) (regularity and absence of guaranteed smoothing); [Theorem 6.4 and Remark 6.5(2), p. 169](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=172) (initial data and travelling profiles).
