# Existence of an optimal SIRI control

This page concerns the finite-horizon problem of choosing protection and vaccination inputs for the SIRI epidemic model with reinfection so as to minimize a cost that is linear in the inputs, and asks whether a minimizing input pair exists.

**Controlled SIRI model.** Population fractions $x_S,x_I,x_R\in[0,1]$ with $x_S+x_I+x_R=1$ evolve under a protection input $u_P(t)\in[u_{P\min},1]$ (the factor by which contacts are scaled; $u_P=1$ means no protection) and a vaccination input $u_V(t)\in[0,u_{V\max}]$, both essentially bounded and measurable, where $0<u_{P\min}\le1$ and $0<u_{V\max}<1$, and with rates $\beta>0$, $\hat\beta>0$, $\gamma>0$:

$$\dot x_S=-\beta x_Sx_Iu_P-x_Su_V,\qquad \dot x_I=\beta x_Sx_Iu_P+\hat\beta x_Rx_Iu_P-\gamma x_I,\qquad \dot x_R=-\hat\beta x_Rx_Iu_P+x_Su_V+\gamma x_I .$$

Recovered (or vaccinated) individuals can be reinfected at rate $\hat\beta$. The simplex $\{x \ge 0,\ x_S+x_I+x_R=1\}$ is positively invariant.

**Optimal control problem.** For a horizon $T>0$, a given initial state in the simplex and weights $c_P,c_I,c_V$ (the costs of protection, infection and vaccination), minimize over $[0,T]$ the cost of protection, infection and vaccination, proportional to the mass adopting each,

$$J=\int_0^T\Bigl[c_P\,(x_S+x_R)(1-u_P)+c_I\,x_I+c_V\,x_Su_V\Bigr]dt ,$$

subject to the dynamics and input bounds. An optimal control is an admissible input pair $(u_P,u_V)$ that attains the minimum of $J$.

**Theorem.** An optimal control exists.

## Remarks

The source's claims beyond the statement above. Reinfection at rate $\hat\beta$ interpolates between SIR ($\hat\beta=0$) and SIS ($\hat\beta=\beta$) (Maitra et al. 2025, Section 2). For constant inputs with $u_V^{\rm eq}>0$, the disease-free point $(0,0,1)$ always exists and the endemic point $\bigl(0,\,1-\tfrac{\gamma}{\hat\beta u_P^{\rm eq}},\,\tfrac{\gamma}{\hat\beta u_P^{\rm eq}}\bigr)$ exists iff $\gamma<\hat\beta u_P^{\rm eq}$; the disease-free point is locally asymptotically stable if $\gamma>\hat\beta u_P^{\rm eq}$, and the endemic point if $\gamma<\hat\beta u_P^{\rm eq}$ (Section 2, Proposition 1, which proves only these sufficient conditions). Once vaccination empties the susceptible class, persistence is decided by the reinfection reproduction number $\hat\beta u_P^{\rm eq}/\gamma$.

- The source's Lemma 2.1 states invariance of the cube $[0,1]^3$, which fails: from $(0,1,1)$, $\dot x_I=\hat\beta u_P-\gamma>0$ when $\hat\beta u_P>\gamma$. The simplex $\{x \ge 0,\ x_S+x_I+x_R=1\}$ is positively invariant.

## Sources

- Urmee Maitra, Ashish R. Hota, Rohit Gupta, Alfred O. Hero, "Optimal protection and vaccination against epidemics with reinfection risk", AIMS Mathematics 10 (2025), 10140–10162, <https://doi.org/10.3934/math.2025462>. Published version of arXiv:2504.08191, cited next; locators there refer to the arXiv version.
- U. Maitra, A. R. Hota, R. Gupta, A. O. Hero, "Optimal protection and vaccination against epidemics with reinfection risk", arXiv:2504.08191 (2025), Section 2 (controlled SIRI model, Lemma 2.1, equilibria and Proposition 1), Section 3.1, Theorem 3.2 (existence of an optimal control). <https://doi.org/10.48550/arXiv.2504.08191>
