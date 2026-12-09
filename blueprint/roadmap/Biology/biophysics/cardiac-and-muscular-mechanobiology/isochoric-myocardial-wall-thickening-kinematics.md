# Isochoric systolic wall thickening of a thick-walled cylindrical ventricular shell

Volume conservation of an incompressible thick-walled cylindrical ventricular shell fixes its deformed wall thickness to $h(r_i, \lambda_z) = \sqrt{r_i^2 + (R_o^2 - R_i^2)/\lambda_z} - r_i$, which is strictly decreasing in both endocardial radius $r_i$ and axial stretch $\lambda_z$, forcing systolic wall thickening under contraction.

**Theorem.** Consider an incompressible thick-walled circular cylindrical myocardial shell with reference inner (endocardial) radius $R_i > 0$, reference outer (epicardial) radius $R_o > R_i$, reference wall thickness $H = R_o - R_i > 0$, reference length $L_0 > 0$, and constant wall cross-sectional area parameter $A_0 = R_o^2 - R_i^2 > 0$ (constant wall volume $V_w = \pi A_0 L_0 > 0$). Under an axisymmetric isochoric deformation with longitudinal stretch $\lambda_z = L / L_0 > 0$ and deformed endocardial radius $r_i > 0$:

**1. (Exact deformed wall thickness.)** Wall volume conservation $\pi(r_o^2 - r_i^2) L = \pi(R_o^2 - R_i^2) L_0$ determines the epicardial radius $r_o = \sqrt{r_i^2 + A_0 / \lambda_z}$ and deformed wall thickness $h = r_o - r_i$ uniquely as

$$
h(r_i, \lambda_z) = \sqrt{r_i^2 + \frac{R_o^2 - R_i^2}{\lambda_z}} - r_i > 0.
$$

**2. (Strict systolic wall thickening.)** For all $r_i > 0$ and $\lambda_z > 0$, both partial derivatives are strictly negative:

$$
\frac{\partial h}{\partial \lambda_z} = -\frac{A_0}{2 \lambda_z^2 \sqrt{r_i^2 + A_0/\lambda_z}} < 0, \qquad \frac{\partial h}{\partial r_i} = \frac{r_i}{\sqrt{r_i^2 + A_0/\lambda_z}} - 1 < 0.
$$

Consequently, any systolic contraction combining endocardial inward motion ($0 < r_i \le R_i$) and longitudinal shortening ($0 < \lambda_z \le 1$), with at least one inequality strict, strictly thickens the ventricular wall ($h > H$).

## Depends on

- [Muscular-hydrostat constant-volume cylindrical kinematics](muscular-hydrostat-constant-volume-kinematics.md)
- [Orthotropic active strain with sheetlet thickening](../../physiology/muscle/mathematical-biomechanics/active-contraction/orthotropic-active-strain-with-sheetlet-thickening.md)

## Proof depends on

- [Muscular-hydrostat constant-volume cylindrical kinematics](muscular-hydrostat-constant-volume-kinematics.md)
- [Orthotropic active strain with sheetlet thickening](../../physiology/muscle/mathematical-biomechanics/active-contraction/orthotropic-active-strain-with-sheetlet-thickening.md)

## Sources

- L. A. Taber, *Nonlinear Theory of Elasticity: Applications in Biomechanics* (World Scientific, 2004), Chapter 7, Section 7.2, [doi:10.1142/5452](https://doi.org/10.1142/5452).
- G. A. Holzapfel and R. W. Ogden, "Constitutive modelling of passive myocardium: a structurally based framework for material characterization", *Philosophical Transactions of the Royal Society A* 367 (2009), 3445–3475, Section 2, [doi:10.1098/rsta.2009.0091](https://doi.org/10.1098/rsta.2009.0091).
