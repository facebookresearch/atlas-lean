# Glen's flow law and shallow-ice deformation velocity profile

For ice obeying Glen's power-law flow law with uniform rate factor, a parallel-sided slab on a slope has basal shear stress $\rho_i g H\sin\alpha$ and an explicit deformation velocity profile; the surface deformation speed $u_s - u_b$ grows as thickness to the power $n + 1$ and the deformational flux as $H^{n + 2}$.

**Glen's flow law.** Let $\tau'_{ij}$ denote the deviatoric stress tensor of ice, $\tau_e = \bigl(\tfrac{1}{2}\tau'_{ij}\tau'_{ij}\bigr)^{1/2} \ge 0$ the effective stress (summation over repeated indices), and $\dot{\varepsilon}_{ij}$ the strain-rate tensor, with effective strain rate $\dot{\varepsilon}_e = \bigl(\tfrac{1}{2}\dot{\varepsilon}_{ij}\dot{\varepsilon}_{ij}\bigr)^{1/2}$. Ice obeys Glen's flow law with rate factor $A > 0$ (depending in general on temperature, fabric and impurities) and exponent $n \ge 1$ if

$$
\dot{\varepsilon}_{ij} = A\,\tau_e^{\,n - 1}\,\tau'_{ij}, \qquad \text{so that} \qquad \dot{\varepsilon}_e = A\,\tau_e^{\,n} .
$$

For $n = 1$ the law is $\dot{\varepsilon}_{ij} = A\,\tau'_{ij}$, including zero stress (a Newtonian fluid of viscosity $1/(2A)$); for $n > 1$ it is defined to give $\dot{\varepsilon}_{ij} = 0$ when $\tau_e = 0$. The value $n = 3$ is the usual choice from laboratory and field data.

**Slab setting.** Consider an ice slab of uniform thickness $H > 0$, uniform density $\rho_i > 0$ and uniform rate factor $A$ (isothermal, homogeneous ice), resting on a plane inclined at angle $\alpha \in (0, \pi/2)$ to the horizontal, under gravity $g > 0$. Use coordinates $x$ down-slope and $z \in [0, H]$ normal to the bed. Assume the flow is steady, uniform in $x$ (an infinitely wide and long slab), a simple shear $u = u(z)$ parallel to the bed, with the upper surface free of traction and basal sliding speed $u_b \ge 0$.

**Theorem.** Then the shear stress and the velocity are, for $z \in [0, H]$,

$$
\tau_{xz}(z) = \rho_i g\,(H - z)\sin\alpha, \qquad \tau_b = \tau_{xz}(0) = \rho_i g H \sin\alpha,
$$

$$
u(z) = u_b + \frac{2A}{n + 1}\,(\rho_i g \sin\alpha)^n\,\bigl[H^{n + 1} - (H - z)^{n + 1}\bigr],
$$

so the surface deformation speed and the depth-averaged deformation speed are

$$
u_s - u_b = \frac{2A}{n + 1}\,(\rho_i g \sin\alpha)^n H^{n + 1}, \qquad \bar{u} - u_b = \frac{2A}{n + 2}\,(\rho_i g \sin\alpha)^n H^{n + 1},
$$

and the deformational ice flux is $q = H(\bar{u} - u_b) = \frac{2A}{n + 2}(\rho_i g\sin\alpha)^n H^{n + 2}$.

Proof sketch: in the steady, $x$-uniform slab the down-slope momentum balance is $\partial\tau_{xz}/\partial z = -\rho_i g\sin\alpha$, and the traction-free surface gives $\tau_{xz}(H) = 0$, hence the linear stress. In simple shear the only nonzero deviatoric components are $\tau'_{xz} = \tau'_{zx}$, so $\tau_e = \tau_{xz} \ge 0$ and $du/dz = 2\dot{\varepsilon}_{xz} = 2A\,\tau_{xz}^{\,n}$; integrating from the bed with $u(0) = u_b$ gives the profile, and averaging $H^{n + 1} - (H - z)^{n + 1}$ over $[0, H]$ gives the factor $(n + 1)/(n + 2)$. If $A$ varied with depth, the profile would instead be $u_b + 2(\rho_i g\sin\alpha)^n\int_0^z A(\zeta)(H - \zeta)^n\,d\zeta$.

Scope: the thickness scalings concern deformation, $u_s - u_b$; the total surface speed also includes basal sliding, which may itself depend on thickness. For small $\alpha$, $\sin\alpha$ is replaced by the surface slope; this is the shallow-ice approximation, valid when thickness is small compared with the horizontal scale of the glacier.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. W. Glen, The creep of polycrystalline ice, Proc. Roy. Soc. A 228 (1955), 519–538, [DOI:10.1098/rspa.1955.0066](https://doi.org/10.1098/rspa.1955.0066)
- W. S. B. Paterson, The Physics of Glaciers, 3rd ed., Pergamon (1994), Chapters 5 and 11, [DOI:10.1016/C2009-0-14802-X](https://doi.org/10.1016/C2009-0-14802-X)
