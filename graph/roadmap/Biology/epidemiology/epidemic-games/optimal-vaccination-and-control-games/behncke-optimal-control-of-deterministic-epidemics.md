# Behncke's optimal control of deterministic epidemics

For SIR epidemics controlled by vaccination, isolation or health promotion with convex costs, optimal vaccination and isolation are bang-bang with at most one switch from maximal effort to none, while optimal health promotion, which lowers the contact rate, is concentrated early in the epidemic.

Let the SIR model $\dot S=-\beta(1-w)SI-vS$, $\dot I=\beta(1-w)SI-(\gamma+q)I$ on $[0,T]$ have $\beta,\gamma>0$, vaccination rate $v(t)\in[0,v_{\max}]$, isolation rate $q(t)\in[0,q_{\max}]$ and health-promotion level $w(t)\in[0,w_{\max}]$, $w_{\max}<1$, each measurable, and consider separately the problems of minimizing $\int_0^T(c_I\beta(1-w)SI+C(\cdot))dt$ with infection cost $c_I>0$ and control cost $C$ linear in $vS$, linear in $qI$, or convex increasing in $w$.

**Theorem (Behncke, 2000).** Under the hypotheses above, optimal controls exist; the optimal vaccination and isolation controls are bang-bang with at most one switch, of the form

$$
u^*(t)=u_{\max}\,\mathbf{1}_{[0,t_s)}(t),\qquad u\in\{v,q\},\ t_s\in[0,T],
$$

and the optimal health-promotion control is nonincreasing in time; vaccination reduces the final size more per unit effort when applied early, whereas isolation is most effective around the epidemic peak relative to its cost.

## Depends on

None.

## Proof depends on

- [Final susceptible fraction as a function of the first integral](../../behavior-and-control/optimal-control-of-epidemics/final-susceptible-of-first-integral.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The three control problems for the SIR model and existence of optimal controls.
2. Adjoint analysis and the sign structure of the switching functions.
3. Bang-bang structure for linear controls and monotonicity of the convex health-promotion control.

## Sources

- [H. Behncke, *Optimal control of deterministic epidemics*, Optimal Control Applications and Methods 21 (2000), 269-285](https://doi.org/10.1002/oca.678)
