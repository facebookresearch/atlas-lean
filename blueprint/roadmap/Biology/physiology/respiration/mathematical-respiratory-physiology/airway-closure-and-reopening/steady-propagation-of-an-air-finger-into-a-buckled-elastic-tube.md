# Steady propagation of an air finger into a buckled elastic tube

An inviscid air finger with internal pressure $p_b^*$ advances at constant speed $U$ into an infinitely long elastic tube
(undeformed midplane radius $R$, wall thickness $h$, Young's modulus $E$, Poisson's ratio $\nu$) filled with a Newtonian
liquid of viscosity $\mu$; the surface tension $\sigma^*$ of the air–liquid interface is constant. Here $R, h, E, \mu, U,
\sigma^* > 0$ and $|\nu| < 1$ (page restriction, needed for the displayed formulas to be defined; not a statement of the source). In the laboratory frame
the finger advances in the negative $x_3$-direction, and far ahead of the tip the liquid is at rest and the tube is in a
uniformly buckled state with cross-sectional area $A_\infty^* = 4 R^2 A_\infty$. Lengths are scaled by $R$, velocities by
$U$ and fluid pressure by $\mu U / R$, and the problem is posed in the frame moving with the tip. In that frame the liquid
far ahead of the tip moves with uniform unit axial velocity, $\mathbf u \to \mathbf e_3$ as $\zeta^1 \to -\infty$, so that
the axial flow rate through every cross-section equals $4A_\infty$.

**Fluid.** With $Ca = \mu U / \sigma^*$, the velocity $\mathbf u$ and pressure $p$ satisfy the steady Stokes equations

$$-\frac{\partial p}{\partial x_i} + \frac{\partial}{\partial x_j}\Bigl(\frac{\partial u_i}{\partial x_j} + \frac{\partial u_j}{\partial x_i}\Bigr) = 0, \qquad \frac{\partial u_i}{\partial x_i} = 0,$$

and on the free surface, with unit normal $\mathbf n$ directed out of the fluid and $\kappa$ the sum of the principal
curvatures,

$$u_i n_i = 0, \qquad -p\, n_i + \Bigl(\frac{\partial u_i}{\partial x_j} + \frac{\partial u_j}{\partial x_i}\Bigr) n_j + \frac{1}{Ca}\, \kappa\, n_i = -p_b\, n_i ,$$

with the tip fixed at $x_3 = 0$.

**Wall.** In Lagrangian travelling-wave coordinates $(\zeta^1, \zeta^2) \in \mathbb R \times [0, 2\pi]$ the undeformed
midplane is $\mathbf r = (\cos\zeta^2, \sin\zeta^2, \zeta^1)$ and the deformed one is $\mathbf R = \mathbf r + \mathbf v$. With
base vectors $\mathbf a_\alpha = \mathbf r_{,\alpha}$, $\mathbf A_\alpha = \mathbf R_{,\alpha}$, metric tensors
$a_{\alpha\beta} = \mathbf a_\alpha \cdot \mathbf a_\beta$, $A_{\alpha\beta} = \mathbf A_\alpha \cdot \mathbf A_\beta$ (determinants
$a$, $A$), unit normals $\mathbf n = \mathbf a_1 \times \mathbf a_2 / |\mathbf a_1 \times \mathbf a_2|$,
$\mathbf N = \mathbf A_1 \times \mathbf A_2 / |\mathbf A_1 \times \mathbf A_2|$ and curvature tensors
$b_{\alpha\beta} = \mathbf n \cdot \mathbf a_{\alpha,\beta}$, $B_{\alpha\beta} = \mathbf N \cdot \mathbf A_{\alpha,\beta}$, the strain and
bending tensors are $\gamma_{\alpha\beta} = \frac12 (A_{\alpha\beta} - a_{\alpha\beta})$ and
$\kappa_{\alpha\beta} = -(B_{\alpha\beta} - b_{\alpha\beta})$. The deformed midplane is required to be nondegenerate,
$\mathbf A_1 \times \mathbf A_2 \ne 0$ (so $A > 0$; $a = 1$ for the undeformed cylinder), and admissible variations are
those for which both integrals below are finite (page restrictions). The displacement $\mathbf v$ satisfies, for all
admissible variations,

$$\int_0^{2\pi}\!\!\int_{-\infty}^{\infty} E^{\alpha\beta\gamma\delta}\Bigl(\gamma_{\alpha\beta}\, \delta\gamma_{\gamma\delta} + \frac{1}{12}\Bigl(\frac hR\Bigr)^2 \kappa_{\alpha\beta}\, \delta\kappa_{\gamma\delta}\Bigr) \sqrt a\, d\zeta^1 d\zeta^2 = \frac{1}{12}\Bigl(\frac hR\Bigr)^3 \frac{1}{1 - \nu^2} \int_0^{2\pi}\!\!\int_{-\infty}^{\infty} \Bigl(\frac Rh\Bigr) \mathbf f \cdot \delta\mathbf R\, \sqrt A\, d\zeta^1 d\zeta^2,$$

$$E^{\alpha\beta\gamma\delta} = \frac{1}{2(1 + \nu)}\Bigl(a^{\alpha\gamma} a^{\beta\delta} + a^{\alpha\delta} a^{\beta\gamma} + \frac{2\nu}{1 - \nu}\, a^{\alpha\beta} a^{\gamma\delta}\Bigr),$$

where $a^{\alpha\beta}$ is the contravariant metric of the undeformed midplane and $\mathbf f$ is the traction per unit area of
the deformed midplane, scaled by the bending modulus $K = E\,(h/R)^3 / [12\,(1 - \nu^2)]$.

**Coupling.** On the wall $\mathbf u = \partial\mathbf R / \partial\zeta^1$ (no slip), and

$$f_i = P^{(ext)} N_i - \sigma\, Ca\Bigl(p\, N_i - \Bigl(\frac{\partial u_i}{\partial x_j} + \frac{\partial u_j}{\partial x_i}\Bigr) N_j\Bigr),$$

with $\mathbf N$ the inward normal to the deformed midplane, external pressure $P^{(ext)} = P^{(ext)*}/K$ and dimensionless
surface tension $\sigma = \sigma^*/(RK)$. The problem is governed by $Ca$, $\sigma$ and $A_\infty$ (with $h/R$ and $\nu$
fixed), and the quantity sought is the bubble pressure $p_b$ as a function of them.

**Held clause: the far-behind state.** Behind the tip the source imposes its conditions only at a finite truncation of
the domain (unit axial velocity, traction-free transverse conditions, zero axial gradient of the transverse wall
displacements, and zero axial wall displacement to remove rigid-body motion); it does not state a condition for the
infinite domain far behind the tip, so this page states none.

## Depends on

## Proof depends on

## Sources

- A. L. Hazel and M. Heil, "Three-dimensional airway reopening: the steady propagation of a semi-infinite bubble into a buckled elastic tube", *Journal of Fluid Mechanics* 478 (2003), 47–70, <https://doi.org/10.1017/s0022112002003452>; author-deposited copy of the published article (PDF; equations read from rendered pages) read at <https://eprints.maths.manchester.ac.uk/435/1/S0022112002003452a.pdf>, Section 2 (the model: the opening paragraph, "Far ahead of the finger tip, the fluid is at rest and the tube is in a uniformly buckled state, characterized by its cross-sectional area, $A_\infty^*$", and the finger propagating in the negative $x_3$-direction; Equations (1a)–(2c) for the fluid, (3)–(6) for the Kirchhoff–Love shell, (7)–(8) for the coupling; Section 2.3.2, $A_\infty^*/R^2 = 4A_\infty$ and "in the moving frame, the fluid has uniform unit velocity as $\zeta^1 \to -\infty$ and hence the axial flow rate in any cross-section must equal $4A_\infty$"), read from the rendered pages of the PDF. The truncation of the infinite domain and its end conditions (Equations (9a)–(9c) and the conditions far behind the tip) are numerical approximations of the paper and are not part of the problem stated here; the relation between bubble pressure and propagation speed computed by finite elements is a numerical result. The paper describes its contribution as a fully consistent three-dimensional model of airway reopening, extending the earlier work of Heil (2000) and two-dimensional models.
