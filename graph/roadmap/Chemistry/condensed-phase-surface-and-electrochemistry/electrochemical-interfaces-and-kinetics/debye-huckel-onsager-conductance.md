# Debye–Hückel–Onsager Limiting Law of Molar Conductance

For a dilute fully dissociated symmetric electrolyte, the relaxation and electrophoretic corrections to ionic mobility are each proportional to the Debye screening parameter, giving Kohlrausch's square-root law with explicit coefficients.

Consider a symmetric $z{:}z$ strong electrolyte ($z\ge1$) of molar concentration $c>0$ (mol per unit volume) in a solvent of absolute permittivity $\varepsilon>0$ and viscosity $\eta>0$ at temperature $T>0$, with $e$ the elementary charge, $k_B$ Boltzmann's constant, $N_A$ Avogadro's number and $F=eN_A$. Model the ions as point charges with limiting mobilities $u_\pm^0>0$ moving in a weak uniform field, with Debye–Hückel (linearized Poisson–Boltzmann) ionic atmospheres of inverse screening length

$$
\kappa=ze\sqrt{\frac{2N_Ac}{\varepsilon k_BT}},
$$

and solvent flow governed by the Stokes equations. Let $\Lambda(c)$ be the molar conductivity and $\Lambda_0=zF(u_+^0+u_-^0)$. Then, to first order in $\kappa$, the relaxation field and electrophoretic velocity corrections are

$$
\frac{\Delta X}{X}=-\frac{z^2e^2\kappa}{12\pi(2+\sqrt2)\,\varepsilon k_BT},\qquad \Delta u_\pm=-\frac{ze\kappa}{6\pi\eta},
$$

and consequently, as $c\to0^+$,

$$
\Lambda(c)=\Lambda_0-(\mathcal{A}+\mathcal{B}\Lambda_0)\sqrt c+o(\sqrt c),
$$

with

$$
\mathcal{A}=\frac{z^3e^2F}{3\pi\eta}\sqrt{\frac{2N_A}{\varepsilon k_BT}},\qquad \mathcal{B}=\frac{z^3e^3}{12\pi(2+\sqrt2)\,\varepsilon k_BT}\sqrt{\frac{2N_A}{\varepsilon k_BT}}.
$$

The factor $1/(2+\sqrt2)=q/(1+\sqrt q)$ with $q=1/2$ is Onsager's mobility factor, which for symmetric electrolytes is independent of $u_\pm^0$.

## Context

The Debye–Hückel–Onsager limiting law is the first-principles derivation of Kohlrausch's empirical square-root law for strong electrolytes and a cornerstone of the theory of irreversible processes in ionic solutions.

## Depends on

None.

## Proof depends on

None.

## Expansion

The proof linearizes the Onsager–Fuoss continuity equations for the pair distribution functions in the applied field and the Debye–Hückel atmosphere, solving for the field-induced asymmetric perturbation of the atmosphere; its electric field at the central ion is the relaxation field, which carries the factor $q/(1+\sqrt q)$. The electrophoretic effect follows by summing the Stokes-flow velocities induced by the body force on the atmosphere charge density, giving the velocity shift $ze\kappa X/(6\pi\eta)$ per unit field. Combining $u_\pm=u_\pm^0(1+\Delta X/X)+\Delta u_\pm$ to first order in $\kappa$ and $\Lambda=zF(u_++u_-)$ gives the limiting law, and substituting $\kappa\propto\sqrt c$ gives $\mathcal{A}$ and $\mathcal{B}$; neglected cross terms are $O(\kappa^2)$ up to logarithms, hence $o(\sqrt c)$. For aqueous $1{:}1$ electrolytes at 25 °C these coefficients evaluate to about 60.2 and 0.229 in practical units. Prerequisites: linear-response theory for the two-particle Smoluchowski equations, the Oseen tensor solution of the Stokes equations, and a rigorous control of the remainder.

## Sources

- [L. Onsager, R. M. Fuoss, Irreversible processes in electrolytes. Diffusion, conductance and viscous flow in arbitrary mixtures of strong electrolytes, J. Phys. Chem. 36 (1932) 2689–2778](https://doi.org/10.1021/j150341a001)
