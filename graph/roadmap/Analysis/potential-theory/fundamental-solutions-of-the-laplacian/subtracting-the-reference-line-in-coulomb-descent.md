# The planar logarithmic kernel by descent from the Coulomb kernel

For $r=\sqrt{x^2+y^2}>0$, let $K(r,z)=-1/(4\pi\sqrt{r^2+z^2})$, the three-dimensional Coulomb kernel with the sign for $\Delta$. Its integral in the axial direction diverges, but subtracting the value at reference radius one gives the planar logarithmic kernel:

$$\lim_{N\to\infty}\int_{-N}^N\bigl(K(r,z)-K(1,z)\bigr)\,dz=\frac{\log r}{2\pi}.$$

The subtraction fixes the additive constant by making the result zero at $r=1$.

## Related topics

- [The Newton potential is harmonic away from the origin](newton-potential-harmonic.md): harmonicity of the three-dimensional input away from the pole.
- [The logarithm of the norm is harmonic on the punctured plane](harmonic-on-nhd-log-norm-euclidean-space.md): harmonicity of the resulting logarithm away from the origin.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=275), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 7, Problem 7, formulas (4)–(5) and hint, printed p. 265. Deriving the logarithmic kernel from the Coulomb kernel is posed as an exercise in Problem 7. The proof evaluates the reference-subtracted integral in the full axial variable.
