# Kalman gain with Schur-localized forecast covariance

Let $d,m\ge1$ be integers, $P^f\in\mathbb R^{d\times d}$ a symmetric positive-semidefinite forecast error covariance, and $L\in\mathbb R^{d\times d}$ a symmetric positive-semidefinite taper matrix with $L_{ii}=1$ for $1\le i\le d$. The entry $L_{ij}$ weights the covariance between forecast error coordinates $i$ and $j$. Let $H\in\mathbb R^{m\times d}$ map the state to the observation space and let $R^o\in\mathbb R^{m\times m}$ be the symmetric positive-definite observation noise covariance. The Schur-localized Kalman gain, which maps a discrepancy in observation space to an increment in state space, is the matrix

$$
K_{\mathrm{loc}}=P^f_{\mathrm{loc}}H^\top(HP^f_{\mathrm{loc}}H^\top+R^o)^{-1},\qquad (P^f_{\mathrm{loc}})_{ij}=L_{ij}P^f_{ij}\quad(1\le i,j\le d),
$$

where $\top$ denotes matrix transpose.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. A. Gottwald and A. J. Majda, “A mechanism for catastrophic filter divergence in data assimilation for sparse observation networks,” Nonlinear Processes in Geophysics 20(5) (2013), 705–712, doi:10.5194/npg-20-705-2013, Section 3, equation (4), p. 706, and Section 4, covariance-localization discussion, p. 710.
