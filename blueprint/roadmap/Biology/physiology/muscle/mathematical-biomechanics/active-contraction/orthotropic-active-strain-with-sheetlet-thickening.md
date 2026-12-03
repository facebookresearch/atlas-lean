# Orthotropic active strain with sheetlet thickening

In the active-strain approach, the deformation gradient is split as
$\mathbf{F} = \mathbf{F}_E \mathbf{F}_A$. The **orthotropic activation with sheetlet thickening** of Rossi, Lassila,
Ruiz-Baier, Sequeira and Quarteroni models cardiac tissue. It uses the material fibre, sheetlet and sheetlet-normal
vectors $\mathbf{f}_0$, $\mathbf{s}_0$ and $\mathbf{n}_0$, on this page orthonormal. The active part is

$$\mathbf{F}_A = \mathbf{I} + \gamma_f \, \mathbf{f}_0 \otimes \mathbf{f}_0 + \gamma_s \, \mathbf{s}_0 \otimes \mathbf{s}_0 + \gamma_n \, \mathbf{n}_0 \otimes \mathbf{n}_0 .$$

Here $\gamma_f = \xi_f$ is the cellular shortening along the fibre. The other two coefficients are

$$\gamma_n = \kappa \, \xi_f, \qquad \gamma_s = \frac{1}{(1 + \gamma_f)(1 + \gamma_n)} - 1,$$

where $\kappa > 0$ is a constant linking the cellular shortening to the macroscopic cross-fibre active strain. On this page
$(1 + \gamma_f)(1 + \gamma_n) > 0$.

## Remarks

These remarks are background from the source; they are not part of the definition.

The model is motivated by measurements in which cross-fibre shortening in the left ventricular wall exceeds fibre
shortening, and by the hypothesis that layers of cardiomyocytes, held in an inextensible collagen network, slide over one
another during contraction. The source takes $\kappa$ constant, with value $4$.

The formula for $\gamma_s$ follows from the volume-conservation condition $\det \mathbf{F}_A = 1$.

## Depends on

## Proof depends on

## Sources

- S. Rossi, T. Lassila, R. Ruiz-Baier, A. Sequeira and A. Quarteroni, "Thermodynamically consistent orthotropic activation model capturing ventricular systolic wall thickening in cardiac electromechanics", *European Journal of Mechanics A/Solids* 48 (2014), 129–142, <https://doi.org/10.1016/j.euromechsol.2013.10.009>, pp. 131–133:
    - Section 2.2, the decomposition $\mathbf{F} = \mathbf{F}_E \mathbf{F}_S \mathbf{F}_M$ and the resulting form (7) of $\mathbf{F}_A$;
    - Section 2.3, the motivation from cross-fibre measurements and sliding sheetlets, and the assumptions (9), with $\kappa := -(1 + \kappa')/2 > 0$, $\kappa = 4$ and the volume-conservation condition.

    The orthonormality of $\mathbf{f}_0, \mathbf{s}_0, \mathbf{n}_0$ and the condition $(1 + \gamma_f)(1 + \gamma_n) > 0$ are restrictions of this page. This page states (9) as the model's assumption, as the source does, and does not state the geometric derivation of (8) that motivates it. The thermodynamic part, the configurational-force evolution law (14) and its dissipation inequality, is not stated either.
