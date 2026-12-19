# Zero Dirichlet data outside the unit ball

Let $n\ge2$ and put $D=\{x\in\mathbb R^n:\lVert x\rVert>1\}$, using Euclidean distance from the origin. The following function is harmonic in $D$, extends continuously to $\overline D$ with value zero on the unit sphere, and is not identically zero:

$$
u(x)=\begin{cases}
\log\lVert x\rVert,&n=2,\\
\lVert x\rVert^{2-n}-1,&n\ge3.
\end{cases}
$$

In particular, the boundary value zero does not determine a unique harmonic function in $D$.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§4.10, Remark 4.57(3), p. 135](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=138) (nonzero solutions for zero boundary data outside the closed unit ball).
- Kinnunen, [§4.4, pp. 107–108, calculation preceding Definition 4.16](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=110) (the logarithmic and power radial solutions, including additive constants). See also [§4.3, Example 4.11, p. 104](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=107) for invariance under addition of a constant.
