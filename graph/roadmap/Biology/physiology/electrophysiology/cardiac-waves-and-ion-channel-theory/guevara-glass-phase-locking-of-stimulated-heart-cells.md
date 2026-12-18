# Guevara-Glass phase locking of periodically stimulated cardiac oscillators

Periodic stimulation of a cardiac oscillator reduces to a circle map built from its phase transition curve; for weak, degree-one resetting the rotation number gives a devil's staircase of locking ratios, while strong stimuli give degree-zero maps.

Let a cardiac oscillator have a stable limit cycle of period $T_0>0$ and receive brief stimuli every $\tau T_0$ time units, $\tau>0$, each stimulus at phase $\phi\in\mathbb{R}/\mathbb{Z}$ resetting it to phase $g(\phi)$, the trajectory returning to the cycle before the next stimulus, so that successive stimulus phases obey $\phi_{n+1}=f_\tau(\phi_n)=g(\phi_n)+\tau\pmod1$.

**Theorem (Guevara, Glass and Shrier, 1981; Glass, Guevara, Belair and Shrier, 1984).** Under the hypotheses above, if $g$ is an orientation-preserving homeomorphism of the circle (weak stimuli), then the rotation number $\rho(\tau)$ of the lift $F+\tau$ is continuous and nondecreasing in $\tau$ with

$$
\rho(\tau+1)=\rho(\tau)+1,
$$

it is strictly increasing at every $\tau$ where $\rho(\tau)$ is irrational, and for each rational $p/q$ the set $\{\tau:\rho(\tau)=p/q\}$ is a closed interval with nonempty interior unless $f_\tau^q$ is the identity for the $\tau$ in it. If $g$ has degree zero (strong stimuli), $f_\tau$ is not invertible; for the measured phase transition curves the sources report period-doubling and irregular dynamics.

## Depends on

None.

## Proof depends on

- [Rotation number of a lift](../../../../Dynamics/low-dimensional-dynamics/linearization-of-circle-diffeomorphisms/has-rotation-number.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Phase resetting of a stable limit-cycle oscillator by brief stimuli and the circle map of successive stimulus phases
2. Rotation numbers of the degree-one family obtained from weak stimuli: continuity, monotonicity and plateaus at rational values
3. Degree-zero maps from strong stimuli and the source's measured examples of period doubling and irregular dynamics

## Sources

- [M. R. Guevara, L. Glass and A. Shrier, *Phase locking, period-doubling bifurcations, and irregular dynamics in periodically stimulated cardiac cells*, Science 214 (1981), 1350-1353](https://doi.org/10.1126/science.7313693)
- [L. Glass, M. R. Guevara, J. Belair and A. Shrier, *Global bifurcations of a periodically forced biological oscillator*, Phys. Rev. A 29 (1984), 1348-1357](https://doi.org/10.1103/PhysRevA.29.1348)
