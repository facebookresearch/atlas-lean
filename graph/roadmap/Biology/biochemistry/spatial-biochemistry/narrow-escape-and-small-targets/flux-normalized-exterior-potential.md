# Flux-normalized exterior potential for a sphere with nanotraps

Let $\Gamma_a$ be the union of the absorbing nanotraps on the unit sphere in $\mathbb R^3$ and
$\Gamma_r$ its reflecting complement. Put $E=\{y\in\mathbb R^3:|y|>1\}$. For a real potential $v$ on
$\overline E$, write $\partial_r v$ for the derivative along a ray in the direction of increasing
radius $r=|y|$.

Use the following additional restrictions on the solution class: $v\in C^2(E)\cap C(\overline E)$,
$v$ is bounded near infinity, and $\partial_r v$ extends continuously from $E$ to $E\cup\Gamma_r$.
On $\Gamma_r$ the normal pointing out of $E$ points toward the origin; $\partial_n v$ there is the
negative of this radial derivative's boundary value.

**Definition.** A function in this class is a **flux-normalized exterior potential** if it solves the
mixed boundary-value problem for the Euclidean Laplacian

$$
\Delta v=0\quad\text{in }E,\qquad
v=0\quad\text{on }\Gamma_a,\qquad
\partial_n v=0\quad\text{on }\Gamma_r
$$

and has the prescribed total flux at infinity

$$
\lim_{R\to\infty}\int_{|y|=R}\partial_r v(y)\,dS(y)=-4\pi.
$$

Here $R>1$ and $dS$ is ordinary surface area on the sphere of radius $R$, not a probability measure.

## Depends on

- [Locally circular nanotraps on the unit sphere](locally-circular-nanotraps-on-the-unit-sphere.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md) of order two in $E$.
- [Surface measure on the boundary](../../../biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md) of the ball of radius $R$ in three dimensions.

## Proof depends on

None.

## Sources

- A. E. Lindsay, A. J. Bernoff and M. J. Ward, [First Passage Statistics for the Capture of a Brownian Particle by a Structured Spherical Target with Multiple Surface Traps](https://academicweb.nd.edu/~alindsa1/Publications/SphereFinal.pdf#page=3), *Multiscale Modeling & Simulation* 15 (2017), 74–109, §1, (1.5a)–(1.5b) and the definition of the integration sphere on p. 76; §5, first paragraph on p. 95 for the sign of the normal derivative on the unit sphere. The solution class above is a restriction for this definition, not a regularity result from the paper.
