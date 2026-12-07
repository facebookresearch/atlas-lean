# Two equilibria of a host-vector SEI–SI model

This page asks which nonnegative stationary states a spatial epidemic model with fixed hosts and mobile vectors admits under its conservation laws and zero-flux boundary condition, and whether these states are stable.

**Model.** On a bounded $C^1$ domain $\Omega\subset\mathbb R^d$, fixed hosts with susceptible, exposed and infectious densities $S_h,E_h,I_h$ and mobile vectors with susceptible and infectious densities $S_v,I_v$ satisfy

$$
\begin{aligned}
\partial_tS_h&=-\beta_v(x)S_hI_v, & \partial_tE_h&=\beta_v(x)S_hI_v-\varepsilon E_h, & \partial_tI_h&=\varepsilon E_h,\\
\partial_tS_v&=\Delta\bigl(D(x)S_v\bigr)-\beta_h(x)S_vI_h, & \partial_tI_v&=\Delta\bigl(D(x)I_v\bigr)+\beta_h(x)S_vI_h, &&
\end{aligned}
$$

with zero-flux boundary conditions $\partial_n(DS_v)=\partial_n(DI_v)=0$ on $\partial\Omega$, a positive motility $D(x)$, positive transmission rates $\beta_v,\beta_h$ and incubation rate $\varepsilon>0$. States are written $(S_h,E_h,I_h,S_v,I_v)$. Host density is conserved pointwise and vector mass globally:

$$
S_h+E_h+I_h\equiv N(x),\qquad \int_\Omega\bigl(S_v+I_v\bigr)\,dx\equiv C^* ,
$$

where $N(x)$ is the total host density at $x$ and $C^*$ is the total number of vectors in $\Omega$. Let $|\Omega|_\mu=\int_\Omega dx/D(x)$, the measure of $\Omega$ with respect to $d\mu=dx/D(x)$.

**Proposition (Proposition 2.1).** Let $N\in C(\bar\Omega)$ be positive and $C^*>0$. The only nonnegative stationary solutions satisfying the conservation laws and the boundary condition are $\Bigl(N(x),0,0,\frac{C^*}{|\Omega|_\mu D(x)},0\Bigr)$ (disease-free) and $\Bigl(0,0,N(x),0,\frac{C^*}{|\Omega|_\mu D(x)}\Bigr)$ (fully infected). The disease-free state is globally unstable and the fully infected state is globally stable: any introduction of infection eventually infects every host, and all vectors become infectious, distributed with density inversely proportional to their motility.

## Expansion

Stationary vector densities $u$ satisfy $\Delta(Du)=0$ with $\partial_n(Du)=0$, so $Du$ is constant and $u=c/D$; at equilibrium $\beta_vS_hI_v=0$ and $\beta_hS_vI_h=0$, which with $E_h=0$ and the conservation laws leaves only the two listed states, the constant fixed by $\int u=C^*$. Instability of the disease-free state and stability of the infected one follow because $I_h$ is nondecreasing and the weighted vector total $a=s_v+i_v=D(S_v+I_v)$ solves the pure diffusion problem $\partial_ta-D\Delta a=0$ with $\partial_na=0$, so $a$ converges to its mean with respect to $dx/D$; the infection equation reduces to a scalar nonlocal reaction–diffusion equation $\partial_ti_v-D\Delta i_v=(a-i_v)f(t,x,i_v)$ with $f\ge0$ eventually bounded below, forcing $i_v\to a$.

## Sources

- O. Martin, Y. Fernandez-Diclo, J. Coville, C. Bruchou and S. Soubeyrand, "Equilibrium and sensitivity analysis of a spatio-temporal host-vector epidemic model", arXiv:2002.07542 (2020), Section 2.1, Proposition 2.1, <https://doi.org/10.48550/arXiv.2002.07542>.
