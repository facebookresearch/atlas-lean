# Tridiagonal form of the interior Richards balance

Each linearized flux uses one increment from each side of its interface.
The fluxes above and below an interior layer share that layer's increment,
so its water balance involves just three increments.

Fix an interior layer $i$. Let $x_{i-1},x_i,x_{i+1}$ be real changes in
volumetric liquid content. Let $\Delta z_i>0$ denote layer $i$'s thickness
in mm, $\Delta t>0$ the step duration in seconds and $e_i$ a real sink rate
in mm/s, positive for removal. With upward flux positive, write the two
affine fluxes in mm/s using real coefficients $q_j,L_j,U_j$:

$$
\widehat q_j=q_j+L_j x_j+U_j x_{j+1},\qquad j\in\{i-1,i\}.
$$

The local balance

$$
\frac{\Delta z_i}{\Delta t}x_i=-\widehat q_{i-1}+\widehat q_i-e_i
$$

holds if and only if the increments satisfy the tridiagonal row

$$
-L_{i-1}x_{i-1}
+\left(L_i-U_{i-1}-\frac{\Delta z_i}{\Delta t}\right)x_i
+U_i x_{i+1}=q_{i-1}-q_i+e_i.
$$

**CLM5 column.** Use the mesh and admissible data of the
[CLM5 interface flux](clm5-linearized-soil-water-flux.md), with $N\ge 2$
and $\Delta z_i=b_i-b_{i-1}$. Let $I\in\mathbb R$ be the net surface input
(positive into the column) and $E\ge 0$ the total transpiration, both in
mm/s. For $E>0$, take the effective root fractions $r_{e,i}$ from
(7.69)–(7.70) as prescribed inputs and set $e_i=r_{e,i}E$. For $E=0$,
set every $e_i=0$ without evaluating (7.69).

For a step of duration $\Delta t>0$ seconds, a **discrete solution** is a
vector $x\in\mathbb R^N$ of increments satisfying

$$
\frac{\Delta z_i}{\Delta t}x_i=-\widehat q_{i-1}+\widehat q_i-e_i,
\qquad 1\le i\le N,
$$

where the fluxes are

$$
\widehat q_j=\begin{cases}
-I & j=0,\\
q_j+L_j x_j+U_j x_{j+1} & 1\le j<N,\\
0 & j=N.
\end{cases}
$$

The interface law supplies $q_j,L_j,U_j$ at the internal boundaries.
The affine-row equivalence applies for $2\le i\le N-1$. When $N=2$ both
layers have a boundary flux and there is no interior row. With initial liquid
content $\theta_i$, the new volumetric content is $\theta_i+x_i$ and the
change in stored water depth is $x_i\Delta z_i$ in mm.

## Depends on

- [Linearized CLM5 soil water flux on admissible inputs](clm5-linearized-soil-water-flux.md)

## Proof depends on

None.

## Sources

- D. Lawrence et al., [*Technical Description of version 5.0 of the Community Land Model (CLM)*](https://www.cesm.ucar.edu/models/cesm2/land/CLM50_Tech_Note.pdf), NCAR, February 2018, CLM5 Documentation PDF dated 23 March 2020. Affine substitution and interior row: §7.3.2, pp. 85–88, (7.66), (7.71)–(7.77), (7.94)–(7.97). Column and boundary data: §2.2.1, pp. 17–18, Table 2.3, §§7.2–7.3, pp. 82–83, (7.37)–(7.46), §7.3.2, pp. 85–89, Fig. 7.2, (7.64)–(7.70), (7.89), the zero-flux condition preceding (7.98), and (7.104).
