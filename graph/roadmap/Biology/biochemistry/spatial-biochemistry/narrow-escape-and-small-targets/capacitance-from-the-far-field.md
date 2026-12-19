# Capacitance of a sphere from its far-field potential

On the unit sphere in $\mathbb R^3$, fix $N\ge 1$ [locally circular absorbing nanotraps](locally-circular-nanotraps-on-the-unit-sphere.md)
with a reflecting surface elsewhere. Assume there is exactly one [exterior potential](flux-normalized-exterior-potential.md)
$v$ in the classical solution class specified there, with total flux $-4\pi$ at infinity.
Assume also that $v(y)$ has a finite, nonzero limit as $|y|\to\infty$.

**Definition.** The **capacitance** of this target is the nonzero real number $C_0$ specified by

$$
\lim_{|y|\to\infty}v(y)=-\frac{1}{C_0}.
$$

Existence and uniqueness of the potential and existence and nonvanishing of the limit are hypotheses,
not conclusions of this definition.

## Depends on

- [Locally circular nanotraps on the unit sphere](locally-circular-nanotraps-on-the-unit-sphere.md)
- [Flux-normalized exterior potential for a sphere with nanotraps](flux-normalized-exterior-potential.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Lindsay, Bernoff and Ward write the far field in
§1, (1.5c), p. 76, as

$$
v(y)=\frac{1}{|y|}-\frac{1}{C_0}\left(1-\frac{p\cdot y}{|y|^3}\right)+\cdots
\qquad (|y|\to\infty),
$$

where $p\in\mathbb R^3$ is the dipole moment of the target. They identify $-1/C_0$ by taking the
far-field limit in §3, p. 88, just after (3.36). Only the constant term enters the definition above.

## Sources

- A. E. Lindsay, A. J. Bernoff and M. J. Ward, [First Passage Statistics for the Capture of a Brownian Particle by a Structured Spherical Target with Multiple Surface Traps](https://academicweb.nd.edu/~alindsa1/Publications/SphereFinal.pdf#page=3), *Multiscale Modeling & Simulation* 15 (2017), 74–109, §1, (1.5a)–(1.5c) on p. 76 and §3, the comparison with (1.5c) between (3.36) and Principal Result 3.1 on p. 88.
