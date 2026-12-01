# The electric field vanishes in an empty cavity of a conductor

If a bounded charge-free cavity is enclosed by conducting material, the potential is constant on the cavity wall and therefore constant inside, so the field in the cavity is zero whatever charges lie outside the conductor.

Let $U \subset \mathbb R^3$ be a nonempty bounded open set (the cavity) and let $\phi$ be continuous on $\overline U$ and harmonic on $U$ (no charge in the cavity). If $\phi = V$ is constant on the boundary $\partial U$ (the inner surface of a conductor in electrostatic equilibrium is an equipotential), then $\phi = V$ on all of $\overline U$, and the field $E = -\nabla\phi$ vanishes on $U$.

No connectedness of $U$ and no regularity of $\partial U$ is needed; the conductor's outer surface and any external charges enter only through the constant $V$.

## Depends on

None.

## Proof depends on

- [Weak maximum principle for harmonic functions](../../../Analysis/potential-theory/maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md)
- [Weak minimum principle for harmonic functions](../../../Analysis/potential-theory/maximum-principle-for-harmonic-functions/exists-mem-frontier-is-min-on-of-harmoni.md)

## Expansion

By the weak maximum principle $\max_{\overline U} \phi$ is attained on $\partial U$, where $\phi = V$, so $\phi \le V$; by the weak minimum principle $\phi \ge V$. Hence $\phi \equiv V$ and its gradient vanishes on the open set $U$. The source gives the physical argument with Gauss's law and the vanishing circulation of an electrostatic field; this shielding is the principle of the Faraday cage.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 5-10; free online edition, California Institute of Technology, [Chapter 5](https://www.feynmanlectures.caltech.edu/II_05.html).
