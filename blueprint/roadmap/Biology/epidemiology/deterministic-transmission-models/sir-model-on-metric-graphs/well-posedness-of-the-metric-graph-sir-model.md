# Well-posedness of the metric-graph SIR model

This page concerns the Cauchy problem for the PDE–ODE SIR model on a finite connected metric graph. The model couples SIR systems at the vertices to heat equations on the edges through inhomogeneous Robin-type exchange conditions. The page asks whether well-prepared initial data determine a solution for all time.

The model is the one of [Mass conservation in the metric-graph SIR model](mass-conservation-in-the-metric-graph-sir-model.md), recalled here. Let $\mathcal G = (\mathcal V, \mathcal E)$ be a finite connected compact metric graph; each edge $e$ is a segment $\Omega_e = [0, \ell_e]$ with $\ell_e \in (0, \infty)$, and $\delta_v \ge 1$ is the number of edges incident to the vertex $v$ (written $e \sim v$). At each vertex $v$ the susceptible, infected and removed populations $(S_v, I_v, R_v)$ satisfy

$$S_v' = -\tau_v S_v I_v, \qquad I_v' = \tau_v S_v I_v - \eta_v I_v + \sum_{e \sim v} \alpha_e^v\, u_e(t, v) - \bar\lambda_v I_v, \qquad R_v' = \eta_v I_v,$$

with $\tau_v, \eta_v > 0$ and $\bar\lambda_v = \sum_{e\sim v} \lambda_e^v$. Infected individuals on edge $e$ have density $u_e(t,x)$ with $\partial_t u_e = d_e\, \partial_x^2 u_e$ ($d_e > 0$) in the interior of $\Omega_e$, and $u_e(t,v)$ is the value of $u_e$ at the endpoint of $\Omega_e$ that corresponds to $v$. At each vertex the vector $\mathbf u_v = (u_e(t,v))_{e\sim v}$ satisfies the exchange condition

$$D_v\, \partial_n \mathbf u_v + K_v\, \mathbf u_v = \Lambda_v \mathbf I_v,$$

where $\partial_n$ is the outward normal derivative (taken componentwise), $D_v = \operatorname{diag}(d_e)_{e\sim v}$, $\Lambda_v = \operatorname{diag}(\lambda_e^v)_{e \sim v}$, $\mathbf I_v = (I_v, \dots, I_v)^{\top} \in \mathbb R^{\delta_v}$, and $K_v = A_v + N_v$ with $A_v = \operatorname{diag}(\alpha_e^v)_{e\sim v}$ and $N_v$ the edge-to-edge exchange matrix with diagonal entries $\sum_{e' \ne e} \nu^v_{e,e'}$ and off-diagonal entries $(N_v)_{e,e'} = -\nu^v_{e',e}$, so that every column of $N_v$ sums to zero. The standing hypotheses are $\alpha_e^v, \lambda_e^v \in (0,1)$, $\sum_{e\sim v} \alpha_e^v \in (0,1)$, $\sum_{e\sim v}\lambda_e^v \in (0,1)$, $\nu^v_{e,e'} \in [0,1)$, $(K_v)_{e,e} \in (0,1)$, and the row diagonal dominance $\sum_{e' \ne e} \nu^v_{e',e} < \alpha_e^v + \sum_{e'\ne e} \nu^v_{e,e'}$ (automatic when every $N_v$ is symmetric).

The initial data are $S_v^0 = S_v(0)$, $I_v^0 = I_v(0)$ and $R_v^0 = R_v(0)$ at each vertex, together with $u_e^0 = u_e(0, \cdot)$ on each $\Omega_e$. A classical solution satisfies the equations and exchange conditions pointwise; $C^{1,2}$ means once continuously differentiable in $t$ and twice in $x$.

**Theorem (well-posedness; Besse and Faye 2021, Theorem 1).** For initial data $S_v^0 > 0$, $I_v^0 \ge 0$ with $\sum_v I_v^0 > 0$, $R_v^0 = 0$, and bounded continuous $u_e^0 \ge 0$ satisfying the exchange condition at $t = 0$, the system has a unique positive global classical solution, $C^1$ in time at the vertices and $C^{1,2}$ on $(0,\infty) \times \mathcal G$ along the edges.

## Depends on

- [Mass conservation in the metric-graph SIR model](mass-conservation-in-the-metric-graph-sir-model.md): the model and its standing hypotheses.

## Proof depends on

- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md): for uniqueness, applied to the difference of two solutions.

## Expansion

Existence is proved by an iteration that alternates the vertex ODEs and the edge heat equations with inhomogeneous Robin data, using the column and row diagonal dominance of $K_v$ for a priori bounds; uniqueness follows from a Gronwall estimate.

## Sources

- C. Besse and G. Faye, "Dynamics of epidemic spreading on connected graphs", Journal of Mathematical Biology (2021), <https://doi.org/10.1007/s00285-021-01602-5>, PMCID PMC8051836 (Theorem 1).
