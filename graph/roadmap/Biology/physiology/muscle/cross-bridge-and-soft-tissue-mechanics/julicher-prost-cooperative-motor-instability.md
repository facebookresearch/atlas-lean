# Julicher-Prost dynamical instability of cooperative motors

For many two-state motors rigidly coupled to one backbone with symmetric potentials and rates, the mean-field force-velocity curve is odd; when its zero-velocity slope changes sign at a critical activity, spontaneous motion with velocities $\pm v^*$ appears by a pitchfork.

Let $N\to\infty$ motors be rigidly attached to a backbone moving with velocity $v$ against friction, switching between two states with periodic potentials and transition rates invariant under $x\mapsto-x$, with activity $\Omega\ge0$ and incommensurate spacing, and let $f_{\mathrm{ext}}(v,\Omega)$, smooth in $(v,\Omega)$, be the external force per motor sustaining velocity $v$ in the mean-field stationary state. Suppose, as computed in the source's model, that $s(\Omega)=\partial_vf_{\mathrm{ext}}(0,\Omega)$ satisfies $s(\Omega_c)=0$, $s'(\Omega_c)<0$ and $\partial_v^3f_{\mathrm{ext}}(0,\Omega_c)>0$.

**Theorem (Julicher and Prost, 1995).** Under the hypotheses above $f_{\mathrm{ext}}(-v,\Omega)=-f_{\mathrm{ext}}(v,\Omega)$, so $v=0$ is stationary at zero load for every $\Omega$. Near $(0,\Omega_c)$ the zero-load stationary velocities are $v=0$ and, for $\Omega>\Omega_c$ close to $\Omega_c$, exactly two others,

$$
v=\pm v^*(\Omega),\qquad v^*(\Omega)=\sqrt{\frac{6\,|s'(\Omega_c)|}{\partial_v^3f_{\mathrm{ext}}(0,\Omega_c)}(\Omega-\Omega_c)}\,\bigl(1+o(1)\bigr),
$$

while for $\Omega<\Omega_c$ close to $\Omega_c$ the only small one is $v=0$.

## Depends on

None.

## Proof depends on

- [Overdamped Smoluchowski equation in a periodic potential](../../../biophysics/brownian-ratchets-and-molecular-motors/overdamped-smoluchowski-equation-in-periodic-potential.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Mean-field two-state model of rigidly coupled motors and its stationary force-velocity relation
2. Oddness of the force-velocity relation for symmetric potentials and rates
3. Local pitchfork of spontaneous motion under a transversal sign change of the zero-velocity slope and a nondegenerate cubic term

## Sources

- [F. Julicher and J. Prost, *Cooperative molecular motors*, Phys. Rev. Lett. 75 (1995), 2618-2621](https://doi.org/10.1103/PhysRevLett.75.2618)
