# Substrate balance along tube characteristics

In the tube model without diffusion, let $s,c,p$ solve the transport equations with the stated initial and inlet data. Assume differentiability in each of the regions $0<y<t$ and $0<t<y$, and continuity along each characteristic back to its starting point. Then

$$
p(y,t)+s(y,t)+\varepsilon c(y,t)=
\begin{cases}
f(t-y),&0<y<t,\\
0,&0<t<y.
\end{cases}
$$

Here $y$ is travel time, $t$ is observation time and $\varepsilon=E_0/S_0$. No value on the front $y=t$ is prescribed by this identity.

## Depends on

- [Enzyme transport in a tube without diffusion](enzyme-transport-in-a-tube-without-diffusion.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Partial derivative as a Fréchet derivative](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv-eq-fderiv-apply.md): identify the two coordinate derivatives.
- [Directional derivative from the gradient](../../../Analysis/real-functions/multivariable-calculus/gradient/has-deriv-at-line-of-has-fderiv-at.md): use direction $(1,1)$ for a characteristic in $(y,t)$.
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): apply it to the weighted sum along that segment.

## Sources

- A. C. Fowler, [*Convective Diffusion of an Enzyme Reaction*](https://people.maths.ox.ac.uk/fowler/papers/1977.1.pdf#page=4), *SIAM Journal on Applied Mathematics* 33 (1977), no. 2, 289–297, §3, p. 292, (20)–(23) with the data (16) on p. 291.
