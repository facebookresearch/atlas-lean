# Constant-field membrane ion-transport model

Under the Goldman–Hodgkin–Katz constant-field assumptions, a single ion species traverses a homogeneous planar membrane slab under steady one-dimensional Nernst–Planck electrodiffusion with a linear electric potential and equilibrium surface partitioning at both faces.

**Definition.** Fix a membrane thickness $a > 0$, positive thermodynamic constants $R, T, F > 0$ (gas constant, absolute temperature, Faraday constant), an ion species of nonzero integer valence $z \in \mathbb{Z} \setminus \{0\}$, a constant intramembrane diffusion coefficient $D > 0$, a common water–membrane partition coefficient $\beta > 0$ at both surfaces, bulk aqueous concentrations $C_{\mathrm{in}}, C_{\mathrm{out}} \ge 0$, and an inside-minus-outside membrane voltage $V \in \mathbb{R}$. Define the **permeability coefficient** and **reduced membrane voltage** by

$$
P = \frac{D\,\beta}{a} > 0, \qquad w = \frac{z F V}{R T} \in \mathbb{R}.
$$

A pair $(c, J)$ consisting of a continuously differentiable intramembrane concentration profile $c : [0, a] \to \mathbb{R}$ and a constant outward molar flux $J \in \mathbb{R}$ satisfies the **constant-field membrane ion-transport model** when:

1. *Constant electric field (linear potential).* The electric potential across the slab is $\phi(x) = V(1 - x/a)$ for $x \in [0, a]$, so $\phi(0) = V$ (inside), $\phi(a) = 0$ (outside), and $\phi'(x) = -V/a$ everywhere (signed outward electric field $+V/a$).
2. *Surface partitioning.* The boundary concentrations inside the membrane faces are

    $$
    c(0) = \beta C_{\mathrm{in}}, \qquad c(a) = \beta C_{\mathrm{out}}.
    $$

3. *Steady one-dimensional electrodiffusion.* At every $x \in [0, a]$, the [one-dimensional Nernst–Planck flux](../../../mathematical-neuroscience/membranes-excitability-and-single-neurons/nernst-potential-and-the-steady-state-cable-equa/nernst-planck-flux.md) equals the constant $J$:

    $$
    J = -D\left(c'(x) + \frac{z F}{R T}\,c(x)\,\phi'(x)\right) = -D\left(c'(x) - \frac{w}{a}\,c(x)\right).
    $$

The **outward electric current density** carried by the species is $I = z F J$.

## Expansion

Statement prerequisites:

- [One-dimensional Nernst–Planck flux](../../../mathematical-neuroscience/membranes-excitability-and-single-neurons/nernst-potential-and-the-steady-state-cable-equa/nernst-planck-flux.md)

## Sources

- O. Alvarez and R. Latorre, "The enduring legacy of the 'constant-field equation' in membrane ion transport", *Journal of General Physiology* 149(10) (2017), 911–920, <https://doi.org/10.1085/jgp.201711839> (PMC5688357): section "The Goldman current equation" (constant field $dV/dx = -\Delta V / a$), section "The Goldman equation for zero-current potential" (four Hodgkin–Katz assumptions and Eq. (17) permeability), and Appendix A, Eqs. (A1)–(A10) (diffusion-coefficient Nernst–Planck form, boundary conditions at $x = 0, a$, $P = D\beta/a$, and $I = z F J$).
