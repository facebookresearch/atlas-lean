# No simultaneous singular arcs in SIRI control

This page concerns the structure of the candidate optimal protection and vaccination inputs in the finite-horizon SIRI optimal control problem when reinfection is more transmissible than first infection, and asks whether both inputs can take singular values on the same time interval.

**Controlled SIRI model.** Population fractions $x_S,x_I,x_R\in[0,1]$ with $x_S+x_I+x_R=1$ evolve under a protection input $u_P(t)\in[u_{P\min},1]$ (the factor by which contacts are scaled; $u_P=1$ means no protection) and a vaccination input $u_V(t)\in[0,u_{V\max}]$, both essentially bounded and measurable, where $0<u_{P\min}\le1$ and $0<u_{V\max}<1$, and with rates $\beta>0$, $\hat\beta>0$, $\gamma>0$:

$$\dot x_S=-\beta x_Sx_Iu_P-x_Su_V,\qquad \dot x_I=\beta x_Sx_Iu_P+\hat\beta x_Rx_Iu_P-\gamma x_I,\qquad \dot x_R=-\hat\beta x_Rx_Iu_P+x_Su_V+\gamma x_I .$$

Recovered (or vaccinated) individuals can be reinfected at rate $\hat\beta$. The simplex $\{x \ge 0,\ x_S+x_I+x_R=1\}$ is positively invariant.

**Optimal control problem.** For a horizon $T>0$ and positive weights $c_P>0$, $c_I>0$, $c_V>0$ (the costs of protection, infection and vaccination), minimize over $[0,T]$ the cost of protection, infection and vaccination, proportional to the mass adopting each,

$$J=\int_0^T\Bigl[c_P\,(x_S+x_R)(1-u_P)+c_I\,x_I+c_V\,x_Su_V\Bigr]dt ,$$

subject to the dynamics and input bounds.

**Candidate optimal inputs and singular arcs.** Write $\mathbf z=(x_C,x_S,x_R)$, where $x_I=1-x_S-x_R$ and the cost state $x_C$ has $\dot x_C$ equal to the integrand of $J$. Then $\dot{\mathbf z}=\mathbf f(\mathbf z)+\mathbf g_P(\mathbf z)u_P+\mathbf g_V(\mathbf z)u_V$ with

$$\mathbf f=\begin{pmatrix}c_P(x_S+x_R)+c_Ix_I\\0\\\gamma x_I\end{pmatrix},\qquad \mathbf g_P=\begin{pmatrix}-c_P(x_S+x_R)\\-\beta x_Sx_I\\-\hat\beta x_Rx_I\end{pmatrix},\qquad \mathbf g_V=\begin{pmatrix}c_Vx_S\\-x_S\\x_S\end{pmatrix}.$$

The candidate optimal inputs $u_P^*,u_V^*$ are inputs that, with their state $\mathbf z^*$ and a costate $\boldsymbol\lambda^*=(\lambda_C,\lambda_S,\lambda_R)$ solving $\dot{\boldsymbol\lambda}^*=-\partial H/\partial\mathbf z$ with $\boldsymbol\lambda^*(T)=(1,0,0)$, minimize the Hamiltonian $H(\mathbf z,\mathbf u,\boldsymbol\lambda)=\langle\boldsymbol\lambda,\mathbf f(\mathbf z)+\mathbf g_P(\mathbf z)u_P+\mathbf g_V(\mathbf z)u_V\rangle$ over the input box for almost every $t$ (Pontryagin's principle). With the switching functions $\phi_P=\langle\boldsymbol\lambda^*,\mathbf g_P(\mathbf z^*)\rangle$ and $\phi_V=\langle\boldsymbol\lambda^*,\mathbf g_V(\mathbf z^*)\rangle$, this gives $u_P^*=u_{P\min}$ where $\phi_P>0$, $u_P^*=1$ where $\phi_P<0$, $u_V^*=u_{V\max}$ where $\phi_V<0$ and $u_V^*=0$ where $\phi_V>0$. An input is singular on an open time interval $I\subset[0,T]$ if its switching function vanishes identically on $I$.

**Proposition.** Suppose the cost weights are positive, $c_P>0$, $c_I>0$ and $c_V>0$, and the initial state has $x_S(0)>0$ and $x_I(0)>0$. If reinfection is more transmissible than first infection, $\hat\beta>\beta$, the candidate optimal inputs $u_P^*$ and $u_V^*$ cannot both be singular on any open time interval.

## Expansion

In Mayer form with an extra cost state, the system is control-affine, $\dot{\mathbf z}=\mathbf f(\mathbf z)+\mathbf g_P(\mathbf z)u_P+\mathbf g_V(\mathbf z)u_V$, so Pontryagin's principle makes each input bang-bang wherever its switching function $\lambda\cdot\mathbf g_P$ or $\lambda\cdot\mathbf g_V$ is nonzero. On a singular arc the switching function and its time derivatives vanish; these derivatives are Lie brackets of $\mathbf f,\mathbf g_P,\mathbf g_V$ paired with the costate. Under $\hat\beta>\beta$ the brackets for a doubly singular arc are linearly independent, forcing a zero costate, which contradicts the maximum principle.

## Remarks

- The source states Proposition 2 for every initial state; the statement above restricts it to $x_S(0)>0$ and $x_I(0)>0$. If $x_S(0)=0$, the source's formula $x_S(t)=\exp\bigl(-\int_0^t(\beta x_Iu_P+u_V)\,d\tau\bigr)x_S(0)$ gives $x_S\equiv0$, and then $u_V$ enters neither the dynamics nor the cost.
- The weights are costs, so they are taken positive. Without this, the statement fails: if $c_P=c_I=c_V=0$, then $J\equiv0$, the costate stays at $(1,0,0)$, and $\phi_P$ and $\phi_V$ vanish identically on $[0,T]$.

## Sources

- Urmee Maitra, Ashish R. Hota, Rohit Gupta, Alfred O. Hero, "Optimal protection and vaccination against epidemics with reinfection risk", AIMS Mathematics 10 (2025), 10140–10162, <https://doi.org/10.3934/math.2025462>. Published version of arXiv:2504.08191, cited next; locators there refer to the arXiv version.
- U. Maitra, A. R. Hota, R. Gupta, A. O. Hero, "Optimal protection and vaccination against epidemics with reinfection risk", arXiv:2504.08191 (2025), Section 4, Proposition 2 (non-simultaneous singularity, under Assumption 4.1). <https://doi.org/10.48550/arXiv.2504.08191>
