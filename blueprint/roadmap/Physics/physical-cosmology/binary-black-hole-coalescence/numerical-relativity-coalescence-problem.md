# Numerical-relativity coalescence problem for two black holes

The merger of two black holes has no closed-form description. It is posed as an initial-boundary value problem for the vacuum Einstein equations: constraint-satisfying data for two black holes on a quasi-circular orbit, a hyperbolic gauge, boundary and inner-boundary treatment, and an extraction procedure that turns the computed spacetime into a waveform at null infinity.

Work in units $G = c = 1$. The *binary black-hole coalescence problem* with parameters $(m_1, m_2, \vec S_1, \vec S_2)$ and initial separation $d$ consists of the following data and requirements.

1. **Field equations.** A globally hyperbolic Lorentzian 4-manifold $(\mathcal{V}, g)$ with $\mathrm{Ric}(g) = 0$, the maximal globally hyperbolic development of the initial data below.
2. **Initial data.** A Riemannian 3-manifold $(\Sigma, \gamma)$ and a symmetric tensor $K$ on it satisfying the Hamiltonian and momentum constraints

    $$
    R(\gamma) + (\operatorname{tr}_\gamma K)^2 - |K|_\gamma^2 = 0, \qquad D^j\big(K_{ij} - \gamma_{ij} \operatorname{tr}_\gamma K\big) = 0 ,
    $$

    asymptotically flat with finite ADM energy, momentum and angular momentum, and containing two marginally outer trapped surfaces whose Christodoulou masses and spins approximate $(m_j, \vec S_j)$. Standard choices are conformally flat Bowen–York extrinsic curvature on $\mathbb{R}^3$ minus two points (puncture data, $\Sigma$ with two extra asymptotically flat ends) or quasi-equilibrium excision data on $\mathbb{R}^3$ minus two balls; quasi-circularity is imposed by a condition on the orbital parameters (for example vanishing radial velocity or minimized eccentricity), and residual eccentricity and spurious initial radiation are part of the error budget.

3. **Gauge and evolution system.** A choice making the evolution equations strongly hyperbolic, for example generalized harmonic coordinates $\Box_g x^\mu = H^\mu$ with constraint damping, or the BSSN formulation with $1 + \log$ slicing and a $\Gamma$-driver shift (moving punctures).
4. **Boundaries.** At an outer boundary at finite radius, constraint-preserving conditions that are approximately non-reflecting, or a compactification reaching null infinity; at the black holes, excision inside apparent horizons (where all characteristics leave the domain) or puncture regularity.
5. **Extraction and frame.** A null tetrad $(l, n, m, \bar m)$ adapted to coordinate spheres $r = R$ and the Weyl scalar $\Psi_4 = -C_{abcd}\, n^a \bar m^b n^c \bar m^d$. The strain at null infinity is defined by $\lim_{R \to \infty} R\,\Psi_4 = \ddot h_+ - i \ddot h_\times$, obtained by extrapolation in $R$ or by Cauchy-characteristic extraction, and expanded in spin-weighted spherical harmonics as $h = \sum_{\ell m} h_{\ell m}\, {}_{-2}Y_{\ell m}$. The radiated energy is $E_{\mathrm{rad}} = \lim_{R\to\infty} \frac{R^2}{16\pi} \int \oint \big|\int_{-\infty}^{t} \Psi_4\, dt'\big|^2 d\Omega\, dt$; the time origin, phase, polarization angle, the integration constants of the double time integral and the asymptotic (BMS) frame must be fixed by stated conventions.

The outputs are the modes $h_{\ell m}(t)$, the radiated energy and linear momentum, and the remnant's mass and spin, read from its apparent horizon or from the late-time ringdown, each with an error estimate from resolution, extraction radius and initial-data contamination.

## Depends on

- [Einstein field equation with matter and cosmological constant](../general-relativity-foundations/einstein-equation-with-matter.md): the field equation of item 1, here in its vacuum case $\mathrm{Ric}(g) = 0$ with $\Lambda = 0$ and $T = 0$

## Proof depends on

None.

## Expansion

This node is to be broken down and is not a single statement to be proved: global existence of the development for binary-black-hole data and its convergence to a single Kerr black hole are open mathematical problems, and the problem is solved numerically. Pages a good expansion adds: the constraint equations and the conformal method; Bowen–York and puncture data; local well-posedness of the vacuum Einstein equations in harmonic gauge (Choquet-Bruhat) and existence of a maximal globally hyperbolic development (Choquet-Bruhat–Geroch); propagation of the constraints under the evolution; the Newman–Penrose scalar $\Psi_4$ and its relation to the transverse-traceless strain in the far zone, connecting to [plane gravitational waves in linearized gravity](../plane-gravitational-waves-in-linearized-gravity.md); the flux formulas for energy and momentum; and the convergence and error-budget conventions of numerical evolutions. Its outputs feed the [radiated energy balance](radiated-energy-and-remnant-mass-bound.md) and the [ringdown model](damped-kerr-ringdown-model.md); its input regime begins where the [leading-order chirp](leading-order-quadrupole-chirp.md) ceases to apply.

## Sources

- Y. Fourès-Bruhat, "Théorème d'existence pour certains systèmes d'équations aux dérivées partielles non linéaires", *Acta Mathematica* 88 (1952), 141–225. [doi:10.1007/BF02392131](https://doi.org/10.1007/BF02392131)
- Y. Choquet-Bruhat and R. Geroch, "Global aspects of the Cauchy problem in general relativity", *Communications in Mathematical Physics* 14 (1969), 329–335. [doi:10.1007/BF01645389](https://doi.org/10.1007/BF01645389)
- J. M. Bowen and J. W. York, "Time-asymmetric initial data for black holes and black-hole collisions", *Physical Review D* 21 (1980), 2047–2056. [doi:10.1103/PhysRevD.21.2047](https://doi.org/10.1103/PhysRevD.21.2047)
- S. Brandt and B. Brügmann, "A Simple Construction of Initial Data for Multiple Black Holes", *Physical Review Letters* 78 (1997), 3606–3609. [doi:10.1103/PhysRevLett.78.3606](https://doi.org/10.1103/PhysRevLett.78.3606)
- F. Pretorius, "Evolution of Binary Black-Hole Spacetimes", *Physical Review Letters* 95 (2005), 121101. [doi:10.1103/PhysRevLett.95.121101](https://doi.org/10.1103/PhysRevLett.95.121101)
- M. Campanelli, C. O. Lousto, P. Marronetti and Y. Zlochower, "Accurate Evolutions of Orbiting Black-Hole Binaries without Excision", *Physical Review Letters* 96 (2006), 111101. [doi:10.1103/PhysRevLett.96.111101](https://doi.org/10.1103/PhysRevLett.96.111101)
- J. G. Baker et al., "Gravitational-Wave Extraction from an Inspiraling Configuration of Merging Black Holes", *Physical Review Letters* 96 (2006), 111102. [doi:10.1103/PhysRevLett.96.111102](https://doi.org/10.1103/PhysRevLett.96.111102)
- N. T. Bishop and L. Rezzolla, "Extraction of gravitational waves in numerical relativity", *Living Reviews in Relativity* 19 (2016), 2. [doi:10.1007/s41114-016-0001-9](https://doi.org/10.1007/s41114-016-0001-9)
