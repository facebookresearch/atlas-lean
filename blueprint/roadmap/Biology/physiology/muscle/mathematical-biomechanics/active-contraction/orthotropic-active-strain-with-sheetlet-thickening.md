# Orthotropic active strain with sheetlet thickening

In the active-strain approach, the deformation gradient is split as
$\mathbf{F} = \mathbf{F}_E \mathbf{F}_A$. The **orthotropic activation with sheetlet thickening** of Rossi, Lassila,
Ruiz-Baier, Sequeira and Quarteroni models cardiac tissue. It uses orthonormal material directions: the fibre $\mathbf{f}_0$,
the sheetlet $\mathbf{s}_0$ and the sheetlet normal $\mathbf{n}_0$. The active part is

$$\mathbf{F}_A = \mathbf{I} + \gamma_f \, \mathbf{f}_0 \otimes \mathbf{f}_0 + \gamma_s \, \mathbf{s}_0 \otimes \mathbf{s}_0 + \gamma_n \, \mathbf{n}_0 \otimes \mathbf{n}_0 .$$

Here $\gamma_f = \xi_f$ is the cellular shortening along the fibre. The other two coefficients are

$$\gamma_n = \kappa \, \xi_f, \qquad \gamma_s = \frac{1}{(1 + \gamma_f)(1 + \gamma_n)} - 1,$$

where $\kappa > 0$ is a constant linking the cellular shortening to the macroscopic cross-fibre active strain. The formula
for $\gamma_s$ is the volume-preservation condition $\det \mathbf{F}_A = 1$; it is defined while
$(1 + \gamma_f)(1 + \gamma_n) > 0$.

For $\kappa > 1$ the cross-fibre active strain is larger in magnitude than the fibre strain. This matches the observation
that cross-fibre shortening in the left ventricular wall exceeds fibre shortening. The model attributes the difference to
layers of cardiomyocytes, held in an inextensible collagen network, sliding over one another. The source takes
$\kappa = 4$.

## Depends on


## Proof depends on

## Sources

- S. Rossi, T. Lassila, R. Ruiz-Baier, A. Sequeira and A. Quarteroni, "Thermodynamically consistent orthotropic activation model capturing ventricular systolic wall thickening in cardiac electromechanics", *European Journal of Mechanics A/Solids* 48 (2014), 129–142, <https://doi.org/10.1016/j.euromechsol.2013.10.009>. Read in the published article PDF on an author's website, rendered as page images (journal pages 131–133):
    - Section 2.2, the decomposition $\mathbf{F} = \mathbf{F}_E \mathbf{F}_S \mathbf{F}_M$ and the resulting form (7) of $\mathbf{F}_A$;
    - Section 2.3, the assumptions (9), with $\kappa := -(1 + \kappa')/2 > 0$ and the volume-conservation condition.

    The source's geometric derivation of (8) has two misprints. It gives the cross-fibre factor as $(1 - \omega\pi)/(h/R + 1)$, although its own definitions $H = 2R + h$ and $\zeta_n = (H' - H)/H$ give $(1 - \omega\pi)/(h/(2R) + 1)$. It also writes the volume-conservation relation with $\xi_f$ on both sides. Neither passage settles the intended reading, so this page states (9) as the model's assumption, as the source does, and not its derivation.

    The thermodynamic part is not stated either: the configurational-force evolution law (14) and its dissipation inequality. The sign condition printed on the chemical term in (14) is the opposite of the one that (12) needs.
