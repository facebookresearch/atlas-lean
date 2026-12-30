# Periodic shallow-water singular limit and slow-mode decoupling

This node concerns the approximation of inviscid shallow-water flow on a periodic $f$-plane by averaging its fast oscillations. In the scaling $F=1$ of Majda and Embid, the Rossby number equals the Froude number $\varepsilon>0$. The data may excite both vortical and inertia-gravity modes.

For the velocity and height perturbation $U^\varepsilon$ at advective time $t$, the target is the following **schematic** approximation. The symbol $o(1)$ is a placeholder until the common interval of existence and the topology for the error have been specified.

$$
U^\varepsilon(t)=e^{-(t/\varepsilon)L}A(t)+o(1)\qquad (\varepsilon\downarrow0).
$$

Here $L$ generates the [fast oscillations](periodic-shallow-water-normal-modes.md) with the sign convention $\partial_s U+LU=0$ in fast time $s$, and $A$ solves the [averaged equation](resonant-shallow-water-triads.md) with the original initial data. The other part of the limit is the identification in (13) and (20): the zero-frequency projection of $A$ evolves by quasigeostrophic potential-vorticity transport from the projected data, independently of the fast amplitudes.

## Depends on

- [Rotating shallow water on the f-plane](f-plane-and-beta-plane-shallow-water-equations.md)
- [Slow and fast modes of periodic rotating shallow water](periodic-shallow-water-normal-modes.md)
- [Averaged equation and triad resonance conditions](resonant-shallow-water-triads.md)
- [Single-layer potential vorticity](../quasigeostrophic-energy-and-enstrophy/potential-vorticity.md)
- [Potential-vorticity transport residual](../quasigeostrophic-energy-and-enstrophy/transport-residual.md)

## Proof depends on

- [Material conservation of shallow-water potential vorticity](../shallow-water-potential-vorticity/shallow-water-potential-vorticity-conser.md) for the potential-vorticity approach to decoupling.

## Expansion

Separate the uniform existence interval and estimates for the periodic initial-value problem from convergence after removing the linear oscillations. Specify the initial-data and solution spaces, the dependence of the interval on the data, and the topology of the remainder in (20). For the slow projection, account for the cancellation of the contributions from pairs of fast modes with opposite frequencies; the resonance conditions alone do not supply this cancellation. The potential-vorticity argument is outlined after (25).

## Sources

- A. J. Majda and P. Embid, [*Averaging over Fast Gravity Waves for Geophysical Flows with Unbalanced Initial Data*](https://math.nyu.edu/inmemoriam/majda/pdfFiles/TheorCompFluidDyn%201998%20Majda%20Embid.pdf), Theoretical and Computational Fluid Dynamics 11 (1998). Section 1, p. 156, gives the periodic setting and advective time scale. In §1.1, pp. 157–159, (3)–(4) and (8)–(13) give the equations, scaling and potential vorticity. This node chooses $F=1$ from the family $F>0$. Its schematic formula combines the profile in (15)–(16), p. 159, with the split into slow and fast parts in (20)–(23), p. 160. The passage after (20) identifies the slow evolution; the paragraph after (25), p. 161, sketches the potential-vorticity approach. The node assigns no norm to the remainder in (20).
