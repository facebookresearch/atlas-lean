# SEYAR vector field

Use order $S,E,Y,A,R,M_S,M_E,M_I$ and write $N=S+E+Y+A+R$,
$u=u(E/N)$, $h=σβ_M M_I/N$ and $m=σ(β_Y Y+β_A A)/N$. The human equations are

$$\begin{aligned}
\dot S &= Ω_H+λ_{RS}R-(h+ξ_H)S, & \dot E &= hS-(γ+ξ_H)E,\\
\dot Y &= γ(1-u)E-(λ_{YR}+ξ_H+δ)Y, & \dot A &= γuE-(λ_{AR}+ξ_H)A,\\
\dot R &= λ_{AR}A+λ_{YR}Y-(λ_{RS}+ξ_H)R.
\end{aligned}$$

The mosquito equations are

$$\dot M_S=Ω_M-(ξ_M+m)M_S,\quad \dot M_E=mM_S-(τ+ξ_M)M_E,\quad \dot M_I=τM_E-ξ_M M_I.$$

The population model uses $N>0$; the field assigns zero to quotients with zero denominator.

## Sources

- [J. B. Aguilar and J. B. Gutierrez, *An Epidemiological Model of Malaria Accounting for Asymptomatic Carriers* (§2, Eq. 4) (not read; unverified)](<https://doi.org/10.1007/s11538-020-00717-y>).
