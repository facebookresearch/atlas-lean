# Tridiagonal interior equations for a Richards step in CLM5

Take a vertical column of $N\ge 3$ active soil layers with the geometry,
hydraulic parameters and initial liquid contents of the
[CLM5 interface flux](clm5-linearized-soil-water-flux.md). Let $\Delta z_i>0$
be the thickness of layer $i$ in mm and $\Delta t>0$ the step duration in
seconds. Prescribe a surface infiltration rate $I\in\mathbb R$ and a
transpiration sink $e_i\in\mathbb R$ for each layer, in mm/s, with positive
$I$ directed into the column and positive $e_i$ denoting removal.

A discrete solution of the linearized water balance is a vector
$x\in\mathbb R^N$ of changes in volumetric liquid content, so that layer $i$
goes from $\theta_i$ to $\theta_i+x_i$. With upward flux positive, take
$\widehat q_0=-I$ at the surface and $\widehat q_N=0$ at the base. For
$1\le i<N$, use the initial interface flux $q_i$ and its two coefficients
$L_i,U_i$ to set $\widehat q_i=q_i+L_i x_i+U_i x_{i+1}$. The required balances are

$$
\frac{\Delta z_i}{\Delta t}x_i=-\widehat q_{i-1}+\widehat q_i-e_i,
\qquad 1\le i\le N.
$$

For every such solution, the equation at each interior layer $2\le i\le N-1$
has the tridiagonal form

$$
-L_{i-1}x_{i-1}
+\left(L_i-U_{i-1}-\frac{\Delta z_i}{\Delta t}\right)x_i
+U_i x_{i+1}=q_{i-1}-q_i+e_i.
$$

## Depends on

- [Linearized soil water flux between layers in CLM5](clm5-linearized-soil-water-flux.md)

## Proof depends on

None.

## Sources

- D. Lawrence et al., [*Technical Description of version 5.0 of the Community Land Model (CLM)*](https://www.cesm.ucar.edu/models/cesm2/land/CLM50_Tech_Note.pdf), NCAR, February 2018, CLM5 Documentation PDF dated 23 March 2020. Column and boundary fluxes: §2.2.1, pp. 17–18, §7.3, pp. 82–83, (7.41)–(7.46), and §7.3.2, p. 88, (7.89) and the zero-flux condition preceding (7.98). Layer balance and interior rows: §7.3.2, pp. 85–88, (7.64)–(7.67), (7.71)–(7.77), (7.94)–(7.97).
