# Higuchi pseudo-steady-state moving-front release model

In Higuchi's moving-boundary model of drug release from a non-swelling, non-eroding matrix loaded above solubility into a perfect sink, a sharp dissolution front separates an undissolved inner region from a depleted outer zone carrying a quasi-steady concentration profile.

**Planar matrix model.** Fix a slab thickness $L > 0$, uniform initial drug loading $A > 0$ per unit volume, matrix drug solubility $C_s \in (0, A)$, and constant diffusivity $D > 0$, with negligible matrix swelling, dissolution, and edge effects. Using coordinates with the perfect-sink release face at $x = 0$ and the matrix on $[0, L]$ (reversed from Mircioiu et al. §3.1.2, which places the sink at $x = h$), the page assumes a receding dissolution front $h : [0, T] \to [0, L)$ that is continuous on $[0, T]$ and continuously differentiable on $(0, T]$, with $h(0) = 0$ and $0 < h(t) < L$ for $t \in (0, T]$, separating the depleted zone $0 \le x \le h(t)$ from the undissolved core $h(t) < x \le L$. For the planar approximation, assume that the initial loading is much higher than the solubility ($A\gg C_s$) and that the dispersed drug particles are much smaller than the slab thickness. Under Higuchi's planar pseudo-steady-state formulation:

1. for $t \in (0, T]$, the dissolved concentration profile in the depleted zone is linear from $0$ at $x = 0$ to $C_s$ at $x = h(t)$:

    $$
    C(x, t) = C_s\,\frac{x}{h(t)}, \qquad 0 \le x \le h(t);
    $$

2. the page states mass conservation in the depleted zone and Fick's first law at $x = 0$ explicitly as

    $$
    M(t) = A h(t) - \int_0^{h(t)} C(x, t)\,dx = \left(A - \frac{C_s}{2}\right) h(t), \qquad \frac{dM}{dt} = D\,\frac{\partial C}{\partial x}(0, t) = \frac{D C_s}{h(t)}
    $$

    for $t \in (0, T]$, with $M(0) = 0$, where $M(t)$ is cumulative drug released per unit area.

**Spherical matrix model.** Fix a non-swellable sphere of radius $a > 0$, uniform initial loading $A > 0$, solubility $C_s \in (0, A)$ with $q = C_s / A \in (0, 1)$, total initial drug $M_\infty = \frac{4}{3}\pi a^3 A$, and constant diffusivity $D > 0$, immersed in a perfect sink ($C(a, t) = 0$). The page assumes a receding undissolved core radius $R : [0, T] \to (0, a]$ that is continuous on $[0, T]$ and continuously differentiable on $(0, T]$, with $R(0) = a$ and $0 < R(t) < a$ for $t \in (0, T]$, separating the undissolved core $0 \le r < R(t)$ from the depleted shell $R(t) < r < a$. Under Higuchi's spherical pseudo-steady-state formulation:

1. for $t \in (0, T]$, the dissolved concentration in the depleted shell is the steady radial harmonic profile with $C(R(t), t) = C_s$ and $C(a, t) = 0$:

    $$
    C(r, t) = C_s\,\frac{R(t)\,(a - r)}{r\,(a - R(t))}, \qquad R(t) < r < a;
    $$

2. the remaining drug $M_{\mathrm{rem}}(t)$ satisfies $M_{\mathrm{rem}}(0) = M_\infty$ and, for $t \in (0, T]$, equals the core drug plus the dissolved drug integrated over the depleted shell, with cumulative release $M_t = M_\infty - M_{\mathrm{rem}}(t)$ driven by Fick's first law across the outer sphere $r = a$:

    $$
    M_{\mathrm{rem}}(t) = \frac{4}{3}\pi R(t)^3 A + \int_{R(t)}^a 4\pi r^2 C(r, t)\,dr, \qquad \frac{dM_t}{dt} = -4\pi a^2 D\,\frac{\partial C}{\partial r}(a, t).
    $$

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Higuchi pseudo-steady-state release from a planar matrix](higuchi-pseudo-steady-state-release.md) solves the planar moving-front balance to obtain the square-root release law.
- [Higuchi release from a spherical matrix](higuchi-release-from-a-spherical-matrix.md) solves the spherical balance for $M_t / M_\infty$ and $t$ as functions of $R / a$, along with the $q \to 0^+$ reduction.
- [Fickian release from a slab into a perfect sink](fickian-release-from-a-slab.md) treats purely dissolved diffusion without a moving dissolution front.

## Sources

- S. Dash, P. N. Murthy, L. Nath and P. Chowdhury, "Kinetic modeling on drug release from controlled drug delivery systems", *Acta Poloniae Pharmaceutica – Drug Research* 67(3) (2010), 217–223, <https://ptfarm.pl/pub/File/Acta_Poloniae/2010/3/217.pdf>: section "Higuchi model" (p. 219), hypotheses (i)–(vi) (loading much higher than solubility, dispersed drug particles much smaller than the slab thickness, 1D diffusion with negligible edge effects, negligible matrix swelling and dissolution, constant diffusivity, perfect sink) and Eq. (7).
- C. Mircioiu, V. Voicu, V. Anuta, A. Tudose, C. Celia, D. Paolino, M. Fresta, R. Sandulovici and I. Mircioiu, "Mathematical Modeling of Release Kinetics from Supramolecular Drug Delivery Systems", *Pharmaceutics* 11(3) (2019), 140, <https://doi.org/10.3390/pharmaceutics11030140> (PMC6471682): section "3.1.2. Steady-State Higuchi’s Moving Boundary Model" (planar linear concentration profile, Eq. (29)) and section "3.1.3. Release from a Spherical Matrix" (spherical harmonic profile Eq. (30), Eqs. (31)–(34)).
- Y.-S. Lin and R.-Y. Tsay, "Drug Release from a Spherical Matrix: Theoretical Analysis for a Finite Dissolution Rate Affected by Geometric Shape of Dispersed Drugs", *Pharmaceutics* 12(6) (2020), 582, <https://doi.org/10.3390/pharmaceutics12060582> (PMC7357057): section "2.1. Mathematical Formulation" (non-swellable spherical carrier, perfect sink) and section "2.5. Higuchi’s Model", Eqs. (13)–(14) (pseudo-steady-state spherical depletion zone and remaining-drug shell integral).
- J. Djuris, S. Cvijic and L. Djekic, "Model-Informed Drug Development: In Silico Assessment of Drug Bioperformance following Oral and Percutaneous Administration", *Pharmaceuticals* 17(2) (2024), 177, <https://doi.org/10.3390/ph17020177> (PMC10892858): section "3. Drug Release Modeling", Eq. (8) (Fick's first law $J = dQ/(A\,dt) = -D\,\partial C/\partial x$) and Eq. (14) (slab Higuchi equation).
