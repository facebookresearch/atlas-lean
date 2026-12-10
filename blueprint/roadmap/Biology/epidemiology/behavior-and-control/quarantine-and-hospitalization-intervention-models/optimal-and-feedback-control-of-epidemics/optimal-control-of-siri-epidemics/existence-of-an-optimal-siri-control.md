# Existence of an optimal SIRI control

This page concerns the finite-horizon problem of choosing protection and vaccination inputs for the SIRI epidemic model with reinfection so as to minimize a cost that is linear in the inputs, and asks whether a minimizing input pair exists.

**Controlled SIRI model.** Population fractions $x_S,x_I,x_R\in[0,1]$ with $x_S+x_I+x_R=1$ evolve under a protection input $u_P(t)\in[u_{P\min},1]$ (the factor by which contacts are scaled; $u_P=1$ means no protection) and a vaccination input $u_V(t)\in[0,u_{V\max}]$, both essentially bounded and measurable, where $0<u_{P\min}\le1$ and $0<u_{V\max}<1$, and with rates $\beta>0$, $\hat\beta>0$, $\gamma>0$:

$$\dot x_S=-\beta x_Sx_Iu_P-x_Su_V,\qquad \dot x_I=\beta x_Sx_Iu_P+\hat\beta x_Rx_Iu_P-\gamma x_I,\qquad \dot x_R=-\hat\beta x_Rx_Iu_P+x_Su_V+\gamma x_I .$$

Recovered (or vaccinated) individuals can be reinfected at rate $\hat\beta$. The simplex $\{x \ge 0,\ x_S+x_I+x_R=1\}$ is positively invariant.

**Optimal control problem.** For a horizon $T>0$, a given initial state in the simplex and weights $c_P,c_I,c_V$ (the costs of protection, infection and vaccination), minimize over $[0,T]$ the cost of protection, infection and vaccination, proportional to the mass adopting each,

$$J=\int_0^T\Bigl[c_P\,(x_S+x_R)(1-u_P)+c_I\,x_I+c_V\,x_Su_V\Bigr]dt ,$$

subject to the dynamics and input bounds. An optimal control is an admissible input pair $(u_P,u_V)$ that attains the minimum of $J$.

**Theorem.** An optimal control exists (Filippov's theorem: the dynamics and running cost are affine in the inputs over a compact convex input set).

## Expansion

In Mayer form with an extra cost state, the system is control-affine, $\dot{\mathbf z}=\mathbf f(\mathbf z)+\mathbf g_P(\mathbf z)u_P+\mathbf g_V(\mathbf z)u_V$, so the set of velocities over the compact convex input box is compact and convex, and Filippov's theorem makes the reachable set at time $T$ compact.

## Sources

- Urmee Maitra, Ashish R. Hota, Rohit Gupta, Alfred O. Hero, "Optimal protection and vaccination against epidemics with reinfection risk", AIMS Mathematics 10 (2025), 10140–10162, <https://doi.org/10.3934/math.2025462>. Published version of arXiv:2504.08191, cited next; locators there refer to the arXiv version.
- U. Maitra, A. R. Hota, R. Gupta, A. O. Hero, "Optimal protection and vaccination against epidemics with reinfection risk", arXiv:2504.08191 (2025), Section 3.1, Theorem 3.2 (existence of an optimal control). <https://doi.org/10.48550/arXiv.2504.08191>
