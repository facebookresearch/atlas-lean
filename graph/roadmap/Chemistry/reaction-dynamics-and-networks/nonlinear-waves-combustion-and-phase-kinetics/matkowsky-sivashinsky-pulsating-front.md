# Matkowsky–Sivashinsky Pulsating Combustion-Front Instability

In the sharp-front model of gasless solid-fuel combustion, the uniformly propagating planar front becomes unstable to one-dimensional pulsations when the reduced activation-energy parameter exceeds $2+\sqrt5$, through a Hopf bifurcation with explicit onset frequency.

Work in units where the thermal diffusivity and the planar front speed equal one. The fuel does not diffuse, the reaction is confined to a sheet $x = F(\mathbf{y},t)$ moving into fresh material at $x>F$, and the reduced temperature $\theta$ satisfies

$$
\theta_t = \Delta\theta \quad (x \ne F), \qquad [\theta] = 0, \qquad [\partial_n\theta] = -V_n, \qquad V_n = \exp\!\big(\nu(\theta_f - 1)\big),
$$

where $V_n$ is the normal speed of the sheet, $\theta_f$ the temperature on it, $n$ the unit normal pointing into the fresh material, $[\cdot]$ the fresh-side value minus the burnt-side value, $\theta \to 0$ ahead of the front and $\theta$ bounded behind it. The parameter $\nu>0$ is the reduced activation energy, one half of the Zeldovich number $E(T_b-T_u)/(RT_b^2)$. The planar front is $F = t$, $\theta = e^{-(x-t)}$ for $x>t$ and $\theta = 1$ for $x<t$.

(i) Dispersion relation. In the frame $\xi = x-t$, the linearized problem has a bounded normal mode proportional to $e^{\omega t + i\mathbf{k}\cdot\mathbf{y}}$ if and only if

$$
\nu\,(1 - \Gamma + 2\omega) = 2\omega\Gamma, \qquad \Gamma = \sqrt{1 + 4\omega + 4k^2}, \quad \operatorname{Re}\Gamma>0,
$$

with $k = |\mathbf{k}|$.

(ii) One-dimensional threshold. For $k=0$ the nontrivial modes satisfy $2\Gamma^2 + (2-2\nu)\Gamma + 2\nu = 0$. The planar front is linearly stable to one-dimensional perturbations for $0<\nu<2+\sqrt5$ and unstable for $\nu>2+\sqrt5$. At $\nu_c = 2+\sqrt5$ a simple pair $\omega = \pm i\Omega_c$ crosses the imaginary axis transversally, with

$$
\Omega_c = \tfrac12\varphi^{3/2} \approx 1.029, \qquad \varphi = \tfrac{1+\sqrt5}{2},
$$

so a Hopf bifurcation produces a one-parameter family of one-dimensional pulsating fronts for $\nu$ near $\nu_c$, whose period tends to $2\pi/\Omega_c$ as $\nu\to\nu_c$.

(iii) Transverse modes. For $k>0$ the oscillatory neutral curve of (i) lies below $\nu_c$ for some wavenumbers, reaching $\nu = 4$ at $k = 1/2$, so in two or three dimensions the planar front first loses stability to non-planar oscillatory (spinning or traveling) modes.

## Context

Pulsating and spinning fronts are observed in self-propagating high-temperature synthesis of ceramics and intermetallics, where they leave layered or helical structures in the product. This theorem identifies the activation-energy threshold that separates steady from oscillatory solid-flame propagation.

## Depends on

None.

## Proof depends on

None.

## Expansion

For (i), perturb the front by $Ae^{\omega t + i\mathbf{k}\cdot\mathbf{y}}$, solve $\phi'' + \phi' - (\omega+k^2)\phi = 0$ on each side with the decaying roots $(-1\mp\Gamma)/2$, and impose continuity of $\theta$, the linearized jump of the normal derivative and the linearized kinetic law $\omega A = \nu(\theta_f - 1)$; eliminating the amplitudes gives the relation. For $k=0$ substitute $\omega = (\Gamma^2-1)/4$ and cancel $\Gamma = 1$ to get the quadratic, whose complex roots have $\operatorname{Re}\Gamma = (\nu-1)/2$; the condition $\operatorname{Re}\Gamma^2 = 1$ reduces to $\nu^2 - 4\nu - 1 = 0$, i.e. $\nu = 2+\sqrt5$, and then $\Gamma = \varphi \pm i\sqrt{\varphi}$ gives $\Omega_c$. The pulsating solutions are obtained in the source by a multiple-scale expansion near $\nu_c$; a rigorous Hopf theorem for this free-boundary problem requires front-fixing coordinates, a functional setting in which the linearization is sectorial, a simple-eigenvalue crossing argument and a center-manifold reduction. Part (iii) is a root-locus computation on the dispersion relation.

## Sources

- [B. J. Matkowsky and G. I. Sivashinsky, Propagation of a pulsating reaction front in solid fuel combustion, SIAM J. Appl. Math. 35 (1978) 465–478](https://doi.org/10.1137/0135038)
