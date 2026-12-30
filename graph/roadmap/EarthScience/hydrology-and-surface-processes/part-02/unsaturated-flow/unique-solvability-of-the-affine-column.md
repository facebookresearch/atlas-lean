# Unique solvability of the affine Richards column balance

Fix an integer $N\ge 2$, a duration $\Delta t>0$ in seconds and layer thicknesses
$h_i>0$ in mm for $1\le i\le N$. Let $\theta_i$ be the initial stored volumetric liquid
fractions and $e_i$ the prescribed sink rates, positive for removal. Take a net surface
input $I$ positive into the column and a zero bottom flux. All rates and fluxes are in mm/s.
For real increments $x_i$, use upward-positive fluxes

$$
Q_0=-I,\qquad Q_N=0,\qquad Q_j=q_j+L_jx_j+U_jx_{j+1}\quad(1\le j<N),
$$

where $q_j,L_j,U_j$ are fixed real coefficients for this step. Put $U_0=L_N=0$.
If for every $1\le i\le N$,

$$
\frac{h_i}{\Delta t}>2\max(L_i,0)+2\max(-U_{i-1},0),
$$

then there is exactly one $x\in\mathbb R^N$ satisfying

$$
\frac{h_i}{\Delta t}x_i=-Q_{i-1}+Q_i-e_i\qquad(1\le i\le N).
$$

This determines the updated fractions $\theta_i+x_i$ before any separate storage
adjustment. It does not assert that they are physically admissible or specify how the
hydraulic coefficients are chosen when a bound is active.

## Depends on

- [Tridiagonal form of the interior Richards balance](clm5-richards-interior-equations.md), for the affine flux convention and boundary data.

## Proof depends on

- [Gerschgorin's circle theorem](../../../../Analysis/numerical-analysis/numerical-linear-algebra/eigenvalue-error-bounds/gerschgorin-circle-theorem.md), applied to the transpose.
- Invertibility of a square matrix is equivalent to invertibility of its transpose.

## Expansion

Check the first and last columns and the case of two layers. For a chosen dry-limit law,
check the inequality on the coefficients it actually uses, including endpoints.

## Sources

The sufficient step-size condition is derived here. For the balance and sign convention
see D. Lawrence et al., *Technical Description of version 5.0 of the Community Land Model
(CLM)*, NCAR, documentation dated 23 March 2020, §7.3.2, pp. 85–89, (7.66), (7.89),
(7.94)–(7.98) and (7.104).
