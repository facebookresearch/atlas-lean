# Hayat–Shang gain ranges for local feedback at both ends

Let $(H_*,V_*)$ be a subcritical steady profile of the Hayat–Shang model on $[0,L]$. Write $x_1=0$ and $x_2=L$. At each end $j\in\{1,2\}$ use a $C^2$ map $B_j:\mathbb R\to\mathbb R$ with $B_j(H_*(x_j))=V_*(x_j)$ and impose $V(t,x_j)=B_j(H(t,x_j))$. Write $b_j=B_j'(H_*(x_j))$ for its gain at the target. If the steady flux $H_*V_*$ is nonzero, it is constant by mass conservation and $V_*>0$ on the interval. In that case put $a_j=-\partial_H P(H_*(x_j),x_j)/V_*(x_j)$ and $d_j=-V_*(x_j)/H_*(x_j)$. The Hayat–Shang two-end gain condition is

$$
b_1\in[a_1,d_1],\qquad b_2\in\mathbb R\setminus[a_2,d_2].
$$

If the steady flux is zero, then $V_*\equiv 0$, and the condition instead is $b_1\le 0$ and $b_2>0$. Each feedback takes the current density at its own end as input. The ranges use only the endpoint target values and, in the moving case, the local values of $\partial_H P$ there; they do not use $S$.

## Depends on

- [Subcritical density–velocity balance laws and the Hayat–Shang source condition](hayat-shang-subcritical-source-condition.md)

## Proof depends on

None.

## Sources

- A. Hayat and P. Shang, Exponential stability of density-velocity systems with boundary conditions and source term for the $H^2$ norm, J. Math. Pures Appl. 153 (2021), 187–212, doi:10.1016/j.matpur.2021.07.001, HAL hal-02190778v2, Section 2, equation (2.4), and Section 2.1, equation (2.7) and Theorem 2.1, equations (2.13)–(2.16).
