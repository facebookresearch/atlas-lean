# The planar logarithmic kernel by descent from the Coulomb kernel

For $r=\sqrt{x^2+y^2}>0$, let $K(r,z)=-1/(4\pi\sqrt{r^2+z^2})$, the three-dimensional Coulomb kernel with the sign for $\Delta$. Its integral in the axial direction diverges, but subtracting the value at reference radius one gives the planar logarithmic kernel:

$$\lim_{N\to\infty}\int_{-N}^N\bigl(K(r,z)-K(1,z)\bigr)\,dz=\frac{\log r}{2\pi}.$$

The subtraction fixes the additive constant by making the result zero at $r=1$.

## Depends on

- [Real logarithm](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md): only positive radii enter the real logarithm.

## Proof depends on

- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): for any $a>0$ the function $L_a(z)=\log((z+\sqrt{a^2+z^2})/a)$ is zero at $z=0$ and has derivative $1/\sqrt{a^2+z^2}$. Thus $L_a(N)$ is the integral on $[0,N]$ and grows without bound. Evenness makes the subtracted integral on $[-N,N]$ equal to $(L_1(N)-L_r(N))/(2\pi)$. In the difference of logarithms the argument is $r(N+\sqrt{1+N^2})/(N+\sqrt{r^2+N^2})$, tending to $r$ after division of both numerator and denominator by $N$. This gives the claimed sign and coefficient. The difference also converges absolutely: rationalizing the difference of inverse square roots gives a numerator $|r^2-1|$ and a denominator at least $2|z|^3$ for $z\ne0$, while both kernels are bounded near $z=0$.

## Related topics

- [The Newton potential is harmonic away from the origin](newton-potential-harmonic.md): harmonicity of the three-dimensional input away from the pole.
- [The logarithm of the norm is harmonic on the punctured plane](harmonic-on-nhd-log-norm-euclidean-space.md): harmonicity of the resulting logarithm away from the origin.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=275), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 7, Problem 7, formulas (4)–(5) and hint, printed p. 265. Deriving the logarithmic kernel from the Coulomb kernel is posed as an exercise in Problem 7. The proof evaluates the reference-subtracted integral in the full axial variable.
