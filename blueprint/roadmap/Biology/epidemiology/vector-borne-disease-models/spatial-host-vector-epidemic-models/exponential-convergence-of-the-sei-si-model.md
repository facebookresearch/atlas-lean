# Exponential convergence of the SEI–SI model

This page concerns how fast solutions of a spatial epidemic model with fixed hosts and mobile vectors approach their long-time limit when hosts and vectors are present and the initial data carry infection. It complements [Two equilibria of a host-vector SEI–SI model](two-equilibria-of-a-host-vector-sei-si-model.md).

**Model.** On a bounded $C^1$ domain $\Omega\subset\mathbb R^d$, fixed hosts with susceptible, exposed and infectious densities $S_h,E_h,I_h$ and mobile vectors with susceptible and infectious densities $S_v,I_v$ satisfy

$$
\begin{aligned}
\partial_tS_h&=-\beta_v(x)S_hI_v, & \partial_tE_h&=\beta_v(x)S_hI_v-\varepsilon E_h, & \partial_tI_h&=\varepsilon E_h,\\
\partial_tS_v&=\Delta\bigl(D(x)S_v\bigr)-\beta_h(x)S_vI_h, & \partial_tI_v&=\Delta\bigl(D(x)I_v\bigr)+\beta_h(x)S_vI_h, &&
\end{aligned}
$$

with zero-flux boundary conditions $\partial_n(DS_v)=\partial_n(DI_v)=0$ on $\partial\Omega$, a positive motility $D(x)$, positive transmission rates $\beta_v,\beta_h$ and incubation rate $\varepsilon>0$. The initial data are $(S_h^0,E_h^0,I_h^0,S_v^0,I_v^0)$, the values of $(S_h,E_h,I_h,S_v,I_v)$ at $t=0$. Host density is conserved pointwise and vector mass globally:

$$
S_h+E_h+I_h\equiv N(x),\qquad \int_\Omega\bigl(S_v+I_v\bigr)\,dx\equiv C^* ,
$$

where $N(x)=S_h^0(x)+E_h^0(x)+I_h^0(x)$ is the total host density at $x$ and $C^*$ is the total number of vectors in $\Omega$. Throughout, as in Proposition 2.1, hosts and vectors are present: $N\in C(\bar\Omega)$ is positive and $C^*>0$. $\|\cdot\|_\infty$ is the sup norm over $\Omega$, and $\langle g\rangle=|\Omega|^{-1}\int_\Omega g\,dx$ is the spatial mean of a function $g$ on $\Omega$.

**Proposition (exponential convergence, Proposition 2.2).** Write $s_v=DS_v$ and $i_v=DI_v$. For smooth nonnegative initial data that carry some infection, $E_h^0+I_h^0\not\equiv0$ or $I_v^0\not\equiv0$, there are constants $C,\lambda>0$ with $\|S_h(t)\|_\infty,\|E_h(t)\|_\infty\le Ce^{-\lambda t}$, $\|s_v(t)\|_\infty\le Ce^{-\lambda t}$, $\|I_h(t)-N\|_\infty\le Ce^{-\lambda t}$, and $\|i_v(t)-\langle i_v(t)\rangle\|_{L^2(\Omega)}\le Ce^{-\lambda t}$, where $\langle\cdot\rangle$ is the spatial mean.

The hypotheses are needed. Disease-free data $(N,0,0,S_v^0,0)$ give $S_h\equiv N$ for all time. Without hosts ($N\equiv0$) the susceptible vectors are never infected, so $s_v$ keeps its positive mean. Without vectors ($C^*=0$) $S_h$ stays equal to $S_h^0$. The source states the proposition for all smooth data; its proof uses that $i_v$ tends to the total vector density, which holds only when hosts and vectors are present and infection is present.

## Expansion

The weighted vector total $a=s_v+i_v=D(S_v+I_v)$ solves the pure diffusion problem $\partial_ta-D\Delta a=0$ with $\partial_na=0$, so $a$ converges to its mean with respect to $dx/D$; the infection equation reduces to a scalar nonlocal reaction–diffusion equation $\partial_ti_v-D\Delta i_v=(a-i_v)f(t,x,i_v)$ with $f\ge0$ eventually bounded below, forcing $i_v\to a$.

## Sources

- O. Martin, Y. Fernandez-Diclo, J. Coville, C. Bruchou and S. Soubeyrand, "Equilibrium and sensitivity analysis of a spatio-temporal host-vector epidemic model", arXiv:2002.07542 (2020), Section 2.1, Proposition 2.2, <https://doi.org/10.48550/arXiv.2002.07542>.
