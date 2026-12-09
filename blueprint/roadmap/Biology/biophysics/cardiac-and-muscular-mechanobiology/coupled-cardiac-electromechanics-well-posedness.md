# Coupled tissue-scale cardiac electromechanics system and solvability

For the linearized tissue-scale cardiac electromechanical model coupling bidomain electrophysiology (with truncated deformation-dependent conductivities) to incompressible linearized active-strain elasticity, weak solutions exist on any finite horizon $[0, T]$ and bounded-gradient weak solutions are unique.

**Theorem (Andreianov–Bendahmane–Quarteroni–Ruiz-Baier).** Let $\Omega \subset \mathbb{R}^3$ be a bounded Lipschitz myocardial domain, let $T > 0$, and set $\Omega_T = \Omega \times (0, T)$. Consider the coupled tissue-scale electromechanical system for displacement $\mathbf{u}$, hydrostatic solid pressure $p$, intracellular and extracellular potentials $v_i, v_e$ (transmembrane potential $v = v_i - v_e$), ionic recovery variable $w$, and scalar active-strain field $\gamma$:

$$
-\nabla\cdot\bigl(\boldsymbol{\sigma}(x, \gamma)\,\mathbf{D}\mathbf{u}\bigr) + \nabla p = \mathbf{f}, \qquad \nabla\cdot\mathbf{u} = 0 \qquad \text{in } \Omega_T,
$$

$$
\chi_m c_m \partial_t v - \nabla\cdot\bigl(\mathbf{M}_i(x, \mathbf{D}\mathbf{u})\nabla v_i\bigr) + \chi_m I_{\mathrm{ion}}(v, w) = I_i^{\mathrm{app}},
$$

$$
\chi_m c_m \partial_t v + \nabla\cdot\bigl(\mathbf{M}_e(x, \mathbf{D}\mathbf{u})\nabla v_e\bigr) + \chi_m I_{\mathrm{ion}}(v, w) = I_e^{\mathrm{app}},
$$

closed by local ODEs for $(w, \gamma)$ driven by $(v, w, \gamma)$, Robin mechanical boundary tractions on $\partial\Omega$, no-flux electrical boundary conditions, and $\int_\Omega v_e\, dx = 0$. Assume the Andreianov–Bendahmane–Quarteroni–Ruiz-Baier structural hypotheses (E.1)–(E.8): uniformly coercive linearized active-strain elasticity tensor $\boldsymbol{\sigma}(x, \gamma)$, **truncated** deformation-dependent conductivity tensors $\mathbf{M}_{i,e}(x, \mathbf{D}\mathbf{u})$ preserving uniform ellipticity and boundedness, cubic-growth FitzHugh–Nagumo-type ionic current $I_{\mathrm{ion}}(v, w)$, compatibility condition $\int_\Omega I_i^{\mathrm{app}}\, dx = \int_\Omega I_e^{\mathrm{app}}\, dx$ (together with $\int_\Omega v_e\, dx = 0$ for a.e. $t \in (0, T)$), and $L^2$ data $v_0, w_0, \gamma_0 \in L^2(\Omega)$, $\mathbf{f} \in L^2(\Omega_T)^3$, $I_{i,e}^{\mathrm{app}} \in L^2(\Omega_T)$.

**1. (Global weak existence.)** There exists at least one weak solution $U = (\mathbf{u}, p, v_i, v_e, v, w, \gamma)$ on $\Omega_T$ with $\mathbf{u} \in L^2(0, T; H^1(\Omega)^3)$, $p \in L^2(\Omega_T)$, $v_{i,e} \in L^2(0, T; H^1(\Omega))$, $v \in L^2(0, T; H^1(\Omega)) \cap L^4(\Omega_T)$, and $w, \gamma \in C^1(0, T; L^2(\Omega))$.

**2. (Weak–strong uniqueness and continuous dependence.)** If a weak solution $U$ additionally satisfies the bounded-gradient regularity $\mathbf{D}\mathbf{u}, \nabla v_i, \nabla v_e \in L^\infty(\Omega_T)$, then it is the unique weak solution for its data and depends continuously on $(\mathbf{f}, I_i^{\mathrm{app}}, I_e^{\mathrm{app}}, v_0, w_0, \gamma_0)$. (Organ-level circulatory hemodynamics and clinical modeling lie outside this tissue-continuum scope.)

## Depends on

- [Holzapfel–Ogden orthotropic strain-energy function for passive myocardium](holzapfel-ogden-orthotropic-myocardial-strain-energy.md)
- [Polyconvexity of Mooney–Rivlin and convexity versus non-polyconvexity of the Holzapfel–Ogden shear coupling](convexity-and-polyconvexity-of-mooney-rivlin-and-holzapfel-ogden-energies.md)
- [Active-stress excitation–contraction coupling in continuum muscle mechanics](active-stress-excitation-contraction-coupling.md)
- [Mechanical power balance and Clausius–Duhem dissipation for active-stress myocardium](clausius-duhem-dissipation-for-active-stress-myocardium.md)
- [Isochoric systolic wall thickening of a thick-walled cylindrical ventricular shell](isochoric-myocardial-wall-thickening-kinematics.md)
- [Orthotropic active strain with sheetlet thickening](../../physiology/muscle/mathematical-biomechanics/active-contraction/orthotropic-active-strain-with-sheetlet-thickening.md)

## Proof depends on

- [Orthotropic active strain with sheetlet thickening](../../physiology/muscle/mathematical-biomechanics/active-contraction/orthotropic-active-strain-with-sheetlet-thickening.md)

## Expansion

Expand this frontier coupled tissue-electromechanics umbrella into self-contained analytical pages:

1. **Faedo–Galerkin existence and weak–strong uniqueness (Andreianov et al. Theorems 3.1 and 4.1):** State the parabolic regularization, uniform energy and $L^4$ bounds, Aubin–Lions compactness for $v$, and the Gronwall weak–strong comparison estimate for bounded-gradient solutions.
2. **Finite-strain incompressible polyconvex coupling:** Remove the conductivity truncation $T_\delta$ and linearized-elasticity assumption by coupling the monodomain/bidomain equations to finite-strain incompressible polyconvex myocardium (replacing the non-rank-one-convex $I_{8fs}^2$ shear coupling by a polyconvex Schröder–Neff invariant) under active strain or active stress.
3. **Stability of segregated active-stress time stepping:** Analyze the stretch-rate instability of naive explicit coupling between $\dot\lambda_f$-dependent active stress $\mathbf{P}_{\mathrm{act}}(\mathbf{F}, \mathbf{w})$ and quasi-static elasticity (Pathmanathan–Whiteley) and state sufficient viscosity or implicit-splitting stability conditions.

## Sources

- B. Andreianov, M. Bendahmane, A. Quarteroni, and R. Ruiz-Baier, "Solvability analysis and numerical approximation of linearized cardiac electromechanics", *Mathematical Models and Methods in Applied Sciences* 25 (2015), 959–993, Definition 2.1, Theorem 3.1, and Theorem 4.1, [doi:10.1142/S0218202515500244](https://doi.org/10.1142/S0218202515500244).
- A. Quarteroni, T. Lassila, S. Rossi, and R. Ruiz-Baier, "Integrated heart—coupling multiscale and multiphysics models for the simulation of the cardiac function", *Computer Methods in Applied Mechanics and Engineering* 314 (2017), 345–407, Sections 3–4, [doi:10.1016/j.cma.2016.05.031](https://doi.org/10.1016/j.cma.2016.05.031).
- P. Pathmanathan and J. P. Whiteley, "A numerical method for cardiac mechanoelectric simulations", *Annals of Biomedical Engineering* 37 (2009), 860–873, [doi:10.1007/s10439-009-9663-8](https://doi.org/10.1007/s10439-009-9663-8).
