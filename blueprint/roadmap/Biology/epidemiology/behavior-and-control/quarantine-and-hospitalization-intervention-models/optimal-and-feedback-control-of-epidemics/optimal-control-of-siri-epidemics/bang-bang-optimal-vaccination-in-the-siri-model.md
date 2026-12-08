# Bang-bang optimal vaccination in the SIRI model

This page concerns the candidate optimal vaccination input in the finite-horizon SIRI optimal control problem with reinfection, and asks under which conditions on the rates, costs and input bounds this input takes only its extreme values.

**Controlled SIRI model.** Population fractions $x_S,x_I,x_R\in[0,1]$ with $x_S+x_I+x_R=1$ evolve under a protection input $u_P(t)\in[u_{P\min},1]$ (the factor by which contacts are scaled; $u_P=1$ means no protection) and a vaccination input $u_V(t)\in[0,u_{V\max}]$, both essentially bounded and measurable, where $0<u_{P\min}\le1$ and $0<u_{V\max}<1$, and with rates $\beta>0$, $\hat\beta>0$, $\gamma>0$:

$$\dot x_S=-\beta x_Sx_Iu_P-x_Su_V,\qquad \dot x_I=\beta x_Sx_Iu_P+\hat\beta x_Rx_Iu_P-\gamma x_I,\qquad \dot x_R=-\hat\beta x_Rx_Iu_P+x_Su_V+\gamma x_I .$$

Recovered (or vaccinated) individuals can be reinfected at rate $\hat\beta$. The simplex $\{x \ge 0,\ x_S+x_I+x_R=1\}$ is positively invariant.

**Optimal control problem.** For a horizon $T>0$ and weights $c_P,c_I,c_V$ (the costs of protection, infection and vaccination), minimize over $[0,T]$

$$J=\int_0^T\Bigl[c_P\,(x_S+x_R)(1-u_P)+c_I\,x_I+c_V\,x_Su_V\Bigr]dt ,$$

subject to the dynamics and input bounds.

**Candidate optimal inputs and singular arcs.** Write $\mathbf z=(x_C,x_S,x_R)$, where $x_I=1-x_S-x_R$ and the cost state $x_C$ has $\dot x_C$ equal to the integrand of $J$. Then $\dot{\mathbf z}=\mathbf f(\mathbf z)+\mathbf g_P(\mathbf z)u_P+\mathbf g_V(\mathbf z)u_V$ with

$$\mathbf f=\begin{pmatrix}c_P(x_S+x_R)+c_Ix_I\\0\\\gamma x_I\end{pmatrix},\qquad \mathbf g_P=\begin{pmatrix}-c_P(x_S+x_R)\\-\beta x_Sx_I\\-\hat\beta x_Rx_I\end{pmatrix},\qquad \mathbf g_V=\begin{pmatrix}c_Vx_S\\-x_S\\x_S\end{pmatrix}.$$

The candidate optimal inputs $u_P^*,u_V^*$ are inputs that, with their state $\mathbf z^*$ and a costate $\boldsymbol\lambda^*=(\lambda_C,\lambda_S,\lambda_R)$ solving $\dot{\boldsymbol\lambda}^*=-\partial H/\partial\mathbf z$ with $\boldsymbol\lambda^*(T)=(1,0,0)$, minimize the Hamiltonian $H(\mathbf z,\mathbf u,\boldsymbol\lambda)=\langle\boldsymbol\lambda,\mathbf f(\mathbf z)+\mathbf g_P(\mathbf z)u_P+\mathbf g_V(\mathbf z)u_V\rangle$ over the input box for almost every $t$ (Pontryagin's principle). With the switching function $\phi_V=\langle\boldsymbol\lambda^*,\mathbf g_V(\mathbf z^*)\rangle$, this gives $u_V^*=u_{V\max}$ where $\phi_V<0$ and $u_V^*=0$ where $\phi_V>0$. The input $u_V^*$ is singular on an open time interval $I\subset[0,T]$ if $\phi_V$ vanishes identically on $I$, and it is never singular if it is singular on no open time interval $I\subset[0,T]$.

**Theorem.** Suppose the initial state has $x_S(0)>0$ and $x_I(0)>0$, and that reinfection is more transmissible than first infection, $\hat\beta>\beta$. If moreover $(\beta-\hat\beta)(c_I-c_P)\ne-\beta c_V\gamma$, $(\beta-\hat\beta)c_I+\beta\hat\beta c_V-\beta c_V\gamma<0$ and $(\beta-\hat\beta)\bigl(c_I-c_P(1-u_{P\min})\bigr)+\beta\hat\beta c_Vu_{P\min}<0$, then $u_V^*$ is never singular: the optimal vaccination policy is bang-bang, switching between $0$ and $u_{V\max}$.

## Expansion

In Mayer form with an extra cost state, the system is control-affine, $\dot{\mathbf z}=\mathbf f(\mathbf z)+\mathbf g_P(\mathbf z)u_P+\mathbf g_V(\mathbf z)u_V$, so Pontryagin's principle makes the vaccination input bang-bang wherever its switching function $\lambda\cdot\mathbf g_V$ is nonzero. On a singular arc the switching function and its time derivatives vanish; these derivatives are Lie brackets of $\mathbf f,\mathbf g_P,\mathbf g_V$ paired with the costate. The parameter inequalities rule out a vaccination-only singular arc, leaving protection as the only input that may take intermediate values.

## Remarks

- The source states Theorem 4.3 for every initial state; the statement above restricts it to $x_S(0)>0$ and $x_I(0)>0$. If $x_S(0)=0$, the source's formula $x_S(t)=\exp\bigl(-\int_0^t(\beta x_Iu_P+u_V)\,d\tau\bigr)x_S(0)$ gives $x_S\equiv0$, and then $u_V$ enters neither the dynamics nor the cost.

## Sources

- Urmee Maitra, Ashish R. Hota, Rohit Gupta, Alfred O. Hero, "Optimal protection and vaccination against epidemics with reinfection risk", AIMS Mathematics 10 (2025), 10140–10162, <https://doi.org/10.3934/math.2025462>. Published version of arXiv:2504.08191, cited next; locators there refer to the arXiv version.
- U. Maitra, A. R. Hota, R. Gupta, A. O. Hero, "Optimal protection and vaccination against epidemics with reinfection risk", arXiv:2504.08191 (2025), Section 4, Theorem 4.3 (non-singularity of the vaccination input, under Assumptions 4.1 and 4.2). <https://doi.org/10.48550/arXiv.2504.08191>
