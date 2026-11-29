# Plane gravitational waves in linearized gravity

Small perturbations $h$ of flat spacetime obey a wave equation in the Lorenz gauge. In the transverse-traceless gauge a vacuum plane wave has exactly two polarizations, and it makes the proper separation of free test masses oscillate with half the wave's amplitude.

Let $\eta = \operatorname{diag}(-1, 1, 1, 1)$ on $\mathbb{R}^4$ (with $c = 1$) and consider metrics $g = \eta + h$ with $h_{\mu\nu}$ symmetric and smooth, to first order in $h$. Put $\bar h_{\mu\nu} = h_{\mu\nu} - \tfrac12 \eta_{\mu\nu} h$ with $h = \eta^{\mu\nu}h_{\mu\nu}$, and $\Box = \eta^{\mu\nu}\partial_\mu\partial_\nu$.

1. Under $h_{\mu\nu} \mapsto h_{\mu\nu} + \partial_\mu\xi_\nu + \partial_\nu\xi_\mu$ the linearized Riemann tensor is unchanged. Every $h$ is gauge equivalent to one in the Lorenz gauge $\partial^\mu \bar h_{\mu\nu} = 0$.
2. In the Lorenz gauge the linearized vacuum Einstein equations are equivalent to $\Box \bar h_{\mu\nu} = 0$.
3. Every vacuum solution of the form $h_{\mu\nu} = \mathrm{Re}\big(\epsilon_{\mu\nu} e^{i\omega(z - t)}\big)$ with $\omega > 0$ is gauge equivalent to one in the transverse-traceless gauge, $h_{0\mu} = 0$, $h^i{}_i = 0$, $\partial^i h_{ij} = 0$, where

    $$
    h_{ij} = \mathrm{Re}\Big[ \big( h_+ (e_x \otimes e_x - e_y \otimes e_y) + h_\times (e_x \otimes e_y + e_y \otimes e_x) \big)_{ij}\, e^{i\omega(z - t)} \Big]
    $$

    for unique $h_+, h_\times \in \mathbb{C}$: the space of physical polarizations is two-dimensional over $\mathbb{C}$.

4. In that gauge the linearized curvature component is $R_{0i0j} = -\tfrac12 \ddot h_{ij}$, and two free test masses at rest at transverse separation $L e_x$ have proper separation $L\big(1 + \tfrac12 \mathrm{Re}(h_+ e^{i\omega(z - t)})\big)$ to first order in $h$.

## Depends on

- [Einstein field equation with matter and cosmological constant](general-relativity-foundations/einstein-equation-with-matter.md): the vacuum field equation $\mathrm{Ric} = 0$ and the curvature convention whose linearization parts 1 and 2 use
- [Geodesic deviation as tidal acceleration](general-relativity-foundations/geodesic-deviation-tidal-acceleration.md): the relative acceleration of free test masses in part 4

## Proof depends on

- [Einstein field equation with matter and cosmological constant](general-relativity-foundations/einstein-equation-with-matter.md): linearizing the Ricci tensor of $\eta + h$
- [Geodesic deviation as tidal acceleration](general-relativity-foundations/geodesic-deviation-tidal-acceleration.md): the deviation equation integrated in part 4

## Expansion

Prerequisites a good expansion adds as pages: the linearized Christoffel symbols and Riemann tensor of $\eta + h$; the linearized Einstein tensor $G^{(1)}_{\mu\nu} = -\tfrac12\Box\bar h_{\mu\nu}$ in the Lorenz gauge; existence of gauge vectors solving $\Box\xi_\nu = -\partial^\mu\bar h_{\mu\nu}$ (solvability of the wave equation); and the residual gauge freedom $\Box\xi = 0$ that removes four more components of a plane wave. The field equation and the geodesic deviation equation are stated on the foundation pages linked above; the expansion linearizes them about $\eta$. With these, part 3 is linear algebra on the symmetric polarization tensors $\epsilon_{\mu\nu}$ satisfying $k^\mu\epsilon_{\mu\nu} = 0$ modulo pure gauge, and part 4 integrates the deviation equation for a short time. The curvature pages of Riemannian geometry give the definitions; the Lorentzian signature changes only signs.

## Sources

- É. É. Flanagan and S. A. Hughes, "The basics of gravitational wave theory", *New Journal of Physics* 7 (2005), 204. [doi:10.1088/1367-2630/7/1/204](https://doi.org/10.1088/1367-2630/7/1/204)
- L. Susskind and A. Cabannes, *General Relativity: The Theoretical Minimum*, Basic Books, New York, 2023, ISBN 978-1-5416-0177-2, Lecture 10 (gravitational waves). [publisher series page](https://www.hachettebookgroup.com/series/the-theoretical-minimum/)
- L. Susskind, The Theoretical Minimum, General Relativity (Fall 2012), lecture 10, "Gravity waves". [lecture page](https://theoreticalminimum.com/courses/general-relativity/2012/fall/lecture-10)
