# The linear balance of uniform drifts of dust and gas

In the [Keplerian sheet of dust and gas with linear drag](dust-and-gas-with-linear-drag.md) with the parameters $\Omega,t_s,\epsilon,V_K>0$ and $\eta$ real, let $u_d,v_d,u_g,v_g$ be real constants and let both fluids move with constant offsets from the background shear:

$$
(U_i,V_i)=\bigl(u_i,\ -\tfrac32\Omega x+v_i\bigr)\qquad(i=d,g).
$$

These fields solve the equations of the sheet if and only if

$$
\begin{aligned}
0&=2\Omega v_d-(u_d-u_g)/t_s,&
0&=-\Omega u_d/2-(v_d-v_g)/t_s,\\
0&=2\Omega v_g+2\eta\Omega V_K+\epsilon(u_d-u_g)/t_s,&
0&=-\Omega u_g/2+\epsilon(v_d-v_g)/t_s.
\end{aligned}
$$

## Depends on

- [Dust and gas with linear drag in the Keplerian sheet](dust-and-gas-with-linear-drag.md)

## Proof depends on

- [Coordinate partial derivative](../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md), with two facts on derivatives of functions of one variable: a constant has the derivative $0$, and $x\mapsto cx+v$ has the derivative $c$ (`hasDerivAt_const`, `HasDerivAt.const_mul` and `HasDerivAt.add_const` in Mathlib)

## Expansion

Compare the linear balance with the equations for the steady drift in the article cited below.

## Related topics

- [Opposite radial drifts of dust and gas](drift-of-dust-and-gas.md): the solution of the linear balance.

## Sources

- [A. N. Youdin and J. Goodman, *Streaming instabilities in protoplanetary disks*, The Astrophysical Journal 620 (2005), 459–469; numbering of arXiv:astro-ph/0409263v1, §2.1, (16), p. 7: background, for the steady drift of the two fluids][youdinGoodman2004streamingv1].

The statement in this form and its proof are derived here.

[youdinGoodman2004streamingv1]: https://arxiv.org/abs/astro-ph/0409263v1
