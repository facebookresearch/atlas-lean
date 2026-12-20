# Instantaneous spread of nonnegative temperature

Let $n\ge1$ and let $g:\mathbb R^n\to\mathbb R$ be bounded and continuous, with $g\ge0$ and $g(y_0)>0$ for some $y_0$. For the heat equation $u_t=\Delta u$ on the whole space, take the Gaussian evolution at positive time,

$$
 u(x,t)=\int_{\mathbb R^n}(4\pi t)^{-n/2}e^{-|x-y|^2/(4t)}g(y)\,dy.
$$

Then $u(x,t)>0$ for **every** $x\in\mathbb R^n$ and every $t>0$. In particular, even a nonzero nonnegative temperature initially confined to a bounded region gives a positive temperature everywhere immediately.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Fundamental solution of the heat equation](../heat-kernel.md)
- [Heat convolution](../heat-convolution.md)

## Proof depends on

- [The heat kernel is positive](../heat-kernel-pos.md): for each fixed point and positive time, the kernel is positive throughout a ball on which the continuous datum is positive.
- [The heat kernel has total mass one](../integral-heat-kernel.md): boundedness of the datum and unit mass give an absolutely convergent integral.
- [A nonnegative function with integral zero vanishes almost everywhere](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md): the nonnegative integrand is nonzero on a set of positive Lebesgue measure, so its integral cannot vanish.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§5.2, Remarks 5.3(3), p. 151](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=154) (strict positivity and propagation), with [formula (5.2), p. 150](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=153).
