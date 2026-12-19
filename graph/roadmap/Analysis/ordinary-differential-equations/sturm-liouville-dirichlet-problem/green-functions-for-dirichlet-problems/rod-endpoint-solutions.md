# Endpoint solutions for steady heat flow with surface loss

For a rod of unit length with heat loss proportional to temperature, the homogeneous steady equation in the normalization $-u''+u=0$ has the endpoint solutions

$$
v(x)=\sinh x,\qquad w(x)=\sinh(1-x),\qquad 0\le x\le 1,
$$

where $\sinh t=(e^t-e^{-t})/2$. Here $v(0)=0$, $w(1)=0$, and $vw'-v'w$ has the constant value $-\sinh 1$.

## Depends on

- [Dirichlet realization of a second-order ordinary differential expression](second-order-dirichlet-realization.md)
- [Wronskian](../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md)
- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/real-exponential-power-series.md)

## Proof depends on

None.

## Expansion

- Prove that $\frac{d}{dx}e^{x}=e^{x}$ and $\frac{d}{dx}e^{-x}=-e^{-x}$ (used without proof in Hunter and Nachtergaele, 2001, §10.3, Example 10.13, p. 257).
- Prove that $\sinh a\cosh b+\cosh a\sinh b=\sinh(a+b)$ for real $a,b$, where $\cosh t=(e^t+e^{-t})/2$ (used without proof in Hunter and Nachtergaele, 2001, §10.3, Example 10.13, p. 257).

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, chapter 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf), World Scientific, 2001, §10.3, Example 10.13, (10.24) and the endpoint solutions and Wronskian below it, p. 257.
