# Linearized CLM5 soil water flux on admissible inputs

This definition applies only when the initial liquid content already meets
both bounds in CLM5 (7.53). It does not extend the hydraulic laws to drier
states.

For $N\ge 2$ active layers, measure depth in mm downwards from the surface.
Let $0=b_0<b_1<\cdots<b_N$ be the boundary depths. Layer $j$ has thickness
$\Delta z_j=b_j-b_{j-1}$ and node depth $b_{j-1}<z_j<b_j$ for $1\le j\le N$.
At the internal boundary $b_i$ with $1\le i<N$, the node spacing is
$d_i=z_{i+1}-z_i$. Take upward flux as positive.

For layer $j$ let $\phi_j\in(0,1]$ be the porosity and $\theta_j,\eta_j$
the initial volume fractions of liquid and ice, respectively. Require
$\eta_j\ge 0$ and $0\le\theta_j\le\phi_j-\eta_j$. Treat $\phi_j$, the soil
exponent $B_j>0$ and the saturated interface conductivities as inputs. CLM5
computes them from composition and depth in (7.49)–(7.52), (7.56)–(7.61)
and (7.63).

Take the signed matric potential at saturation $\psi_{s,j}$ in mm as a
prescribed input. Restrict it to $\psi_{s,j}<0$, as in the mineral-soil
law (7.55). The admissibility conditions on the liquid fraction and the
resulting matric potential $\psi_j$ are

$$
0.01\le \frac{\theta_j}{\phi_j}\le 1,\qquad
\psi_j=\psi_{s,j}\left(\frac{\theta_j}{\phi_j}\right)^{-B_j}\ge -10^8\ \mathrm{mm}.
$$

A bar with index $i$ denotes the arithmetic mean across interface $i$.
At this interface $F_i=\bar\eta_i/\bar\phi_i$ measures pore occupancy by ice.
Given saturated interface conductivity $K_{s,i}>0$ in mm/s, define the
moisture ratio $R_i$, conductivity $K_i$, head gradient $G_i$ and initial
flux $q_i$ by

$$
R_i=\frac{\bar\theta_i}{\bar\phi_i},\qquad
K_i=10^{-6F_i}K_{s,i}R_i^{2B_i+3},\qquad
G_i=\frac{\psi_i-\psi_{i+1}+d_i}{d_i},\qquad q_i=-K_iG_i.
$$

For real liquid-content increments $x_i,x_{i+1}$ the **linearized flux**
in mm/s is

$$
\widehat q_i=q_i+L_i x_i+U_i x_{i+1}.
$$

Use the prescribed potential and conductivity slopes $P_j,D_i$ and flux
coefficients $L_i,U_i$ below, including at admissible endpoints. These are
not defined by differentiating a clipped function.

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

- D. Lawrence et al., [*Technical Description of version 5.0 of the Community Land Model (CLM)*](https://www.cesm.ucar.edu/models/cesm2/land/CLM50_Tech_Note.pdf), NCAR, February 2018, CLM5 Documentation PDF dated 23 March 2020. Geometry: §2.2.1, pp. 17–18, Table 2.3, and §7.3.2, pp. 85–86, (7.64)–(7.66), Fig. 7.2. Hydraulic parameters and bounds: §§7.3–7.3.1, pp. 82–84, (7.41)–(7.53), (7.55)–(7.61), (7.63). Ice and liquid storage constraint: §7.5, p. 90, paragraph after (7.110). Flux convention and coefficients: §7.3.2, pp. 85–88, Fig. 7.2, (7.71)–(7.72), (7.78)–(7.88).
