# Linearized soil water flux between layers in CLM5

Number the hydrologically active soil layers $1,\ldots,N$ from the surface down,
with $N\ge 2$. At each internal interface $1\le i<N$, let
$d_i=z_{i+1}-z_i>0$ be the separation of the nodes of layers $i$ and $i+1$
in mm, with depth $z$ increasing downwards. Flux is positive **upwards**.

For each layer $j$, let $\phi_j\in(0,1]$ be the porosity, $\theta_j$ the
initial volumetric liquid content, $B_j>0$ the soil exponent and
$\psi_{s,j}\in\mathbb R$ the matric potential at saturation in mm. Use the
power law for matric potential $\psi_j$ with CLM5's dry-end constraints:

$$
0.01\le \frac{\theta_j}{\phi_j}\le 1,\qquad
\psi_j=\psi_{s,j}\left(\frac{\theta_j}{\phi_j}\right)^{-B_j}\ge -10^8\ \mathrm{mm}.
$$

Write $\bar\phi_i$ and $\bar\theta_i$ for the arithmetic means of porosity
and liquid content across layers $i,i+1$, and $F_i\in[0,1]$ for their mean
volumetric ice content divided by $\bar\phi_i$. With saturated interface
conductivity $K_{s,i}>0$ in mm/s, the moisture ratio $R_i$, conductivity $K_i$,
head gradient $G_i$ and initial flux $q_i$ are

$$
R_i=\frac{\bar\theta_i}{\bar\phi_i},\qquad
K_i=10^{-6F_i}K_{s,i}R_i^{2B_i+3},\qquad
G_i=\frac{\psi_i-\psi_{i+1}+d_i}{d_i},\qquad q_i=-K_iG_i.
$$

For real increments $x_i,x_{i+1}$ in liquid content, the **linearized
interface flux** in mm/s is

$$
\widehat q_i=q_i+L_i x_i+U_i x_{i+1}.
$$

The coefficients use the following slopes at the bounded inputs:

$$
P_j=-B_j\frac{\psi_j}{\theta_j},\qquad
D_i=(2B_i+3)10^{-6F_i}K_{s,i}\frac{R_i^{2B_i+2}}{2\bar\phi_i},
$$

$$
L_i=-\frac{K_i}{d_i}P_i-D_iG_i,\qquad
U_i=\frac{K_i}{d_i}P_{i+1}-D_iG_i.
$$

## Depends on

- [Porosity of a soil element](../soil-phase-relations/porosity.md)

## Proof depends on

None.

## Sources

- D. Lawrence et al., [*Technical Description of version 5.0 of the Community Land Model (CLM)*](https://www.cesm.ucar.edu/models/cesm2/land/CLM50_Tech_Note.pdf), NCAR, February 2018, CLM5 Documentation PDF dated 23 March 2020. Layer geometry: §2.2.1, pp. 17–18, Table 2.3. Hydraulic laws and bounds: §§7.3–7.3.1, pp. 82–84, (7.41)–(7.55), (7.58)–(7.63). Flux convention and linearization: §7.3.2, pp. 85–88, Fig. 7.2, (7.71)–(7.72), (7.78)–(7.88).
