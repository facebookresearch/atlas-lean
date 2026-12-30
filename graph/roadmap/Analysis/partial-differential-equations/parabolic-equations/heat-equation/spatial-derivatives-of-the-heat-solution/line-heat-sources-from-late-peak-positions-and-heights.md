# Line heat sources from late peak positions and heights

A compactly supported positive Borel measure $\mu$ on the line, of **known** mass $M>0$, evolves by free heat flow with an unknown constant diffusivity $\kappa>0$: its heat profile at time $t>0$ is taken to be the convolution

$$ u(t,x)=\int\frac{1}{\sqrt{4\pi\kappa t}}\,e^{-(x-y)^2/(4\kappa t)}\,d\mu(y).$$

At known positive times $t_j\to\infty$ observe just a position $x_j$ of a global maximum of $u(t_j,\cdot)$ and its height $h_j=u(t_j,x_j)$. If several points tie, any one may be reported. Positions, times and temperatures are given in known units, with known origins. These data determine $\kappa$ and $\mu$ uniquely; neither a full spatial snapshot nor a bound on the source diameter is needed as input.

## Depends on

- [Fundamental solution of the heat equation](../heat-kernel.md): the Gaussian kernel in the convolution, at time $\kappa t$.

## Proof depends on

- [Hausdorff moment determinacy on [0, 1]](../../../../harmonic-analysis/integral-transforms/moment-problem-for-compactly-supported-measures/measure-eq-of-forall-integral-pow-eq.md): a compactly supported measure is determined by its moments, after an affine change of variable.

## Expansion

- Every global maximum of the heat profile of a compactly supported positive measure lies in the closed convex hull of the support, and the rescaled height and the peak position tend to $M/\sqrt{4\pi\kappa}$ and the centroid.
- The analytic implicit function theorem, giving the late peak position as a real analytic function of $1/(4\kappa t)$.
- A real analytic germ is determined by its values on a sequence of distinct points tending to its center.
- The triangular correspondence between the Taylor coefficients of the peak position and height and the central moments of $\mu/M$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=113), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), Theorem 3.1.3, (3.1.14)–(3.1.17), printed p. 103, for the whole-line heat equation and its Gaussian convolution formula, stated there for initial data given by functions; for a measure the convolution above is taken as the definition of the heat profile.

The main result is derived here.
