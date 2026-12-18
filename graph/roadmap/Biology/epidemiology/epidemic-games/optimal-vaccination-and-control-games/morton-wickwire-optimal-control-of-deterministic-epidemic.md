# Morton–Wickwire optimal vaccination/isolation control of a deterministic epidemic

For an SIR epidemic controlled by immunizing susceptibles at a bounded rate, with costs linear in new infections and in control effort, the optimal policy is bang-bang with a single switch: immunize at the maximal rate from the start until a switching time, and not at all afterwards.

Let $S,I\ge 0$ satisfy $\dot S=-\beta SI-u(t)S$, $\dot I=\beta SI-\gamma I$ on $[0,T]$ with $\beta,\gamma>0$, horizon $T\in(0,\infty]$, $S(0),I(0)>0$, and let admissible controls be measurable $u:[0,T]\to[0,u_{\max}]$ with $u_{\max}>0$. The cost is $J(u)=\int_0^T\bigl(a\beta S I+b\,u S\bigr)dt$ with weights $a,b>0$.

**Theorem (Morton and Wickwire, 1974).** Under the hypotheses above, an optimal control exists, has no singular arcs, and is of the form

$$
u^*(t)=\begin{cases}u_{\max},&0\le t<t_s,\\0,&t_s<t\le T,\end{cases}
$$

for a switching time $t_s\in[0,T]$ determined by the vanishing of the switching function $\lambda_S(t)-b$ obtained from the adjoint system; $t_s=0$ (no control) occurs when the immunization cost $b$ is large relative to $a$.

## Depends on

None.

## Proof depends on

- [Final susceptible fraction as a function of the first integral](../../behavior-and-control/optimal-control-of-epidemics/final-susceptible-of-first-integral.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Controlled SIR system, admissible controls and the cost functional.
2. Pontryagin Hamiltonian, adjoint equations and monotonicity of the switching function.
3. Exclusion of singular arcs and the single-switch bang-bang structure.

## Sources

- [R. Morton and K. H. Wickwire, *On the optimal control of a deterministic epidemic*, Advances in Applied Probability 6 (1974), 622-635](https://doi.org/10.2307/1426183)
