# Exact cost gap for tracking with a terminal target

Fix real $T,k,V,q,r,D>0$ and $q_T,C_0\ge 0$, where $D$ is the constant target.
Let $H=L^2([0,T];\mathbb R)$ for Lebesgue measure, with controls identified almost
everywhere and no sign restriction. For $u\in H$ let $C_u$ be the absolutely continuous
state with $C_u(0)=C_0$ and $C_u'=-kC_u+u/V$ almost everywhere. Define

$$
J(u)=\frac{q_T}{2}(C_u(T)-D)^2+
\frac12\int_0^T\big(q(C_u(t)-D)^2+r u(t)^2\big)\,dt.
$$

Let $P$ be the real $C^1$ solution on $[0,T]$ of

$$
P'=2kP+P^2/(rV^2)-q,\qquad P(T)=q_T.
$$

Write $a(t)=k+P(t)/(rV^2)$. Take real $C^1$ functions $s,X$ on $[0,T]$ satisfying

$$
s'=a s+qD,\quad s(T)=-q_TD,\qquad X'=-aX-s/(rV^2),\quad X(0)=C_0.
$$

Set $w=-(PX+s)/(rV)$. Then for every $u\in H$,

$$
J(u)-J(w)=\frac{q_T}{2}(C_u(T)-X(T))^2
+\frac{q}{2}\|C_u-X\|_2^2+\frac{r}{2}\|u-w\|_2^2.
$$

All norms on the right are time norms over $[0,T]$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Is Solution](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-solution-2.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Hamiltonian formula for the scalar Riccati equation in one-compartment control](scalar-riccati-equation-for-one-compartment-control.md)

## Proof depends on

- [State and terminal maps for square-integrable inputs](one-compartment-state-and-terminal-maps.md)
- [Linear equations for the offset and the feedback state](linear-equations-for-shifted-tracking.md)
- [Product rule in integral form](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/add-integral-mul-add-integral.md)

## Expansion

Check the endpoint term in the product rule for $(PX+s)(C_u-X)$, including $q_T=0$.
Compare the shifted terminal condition with the tracking convention in Sontag, §8.3.

## Sources

The gap identity for the shifted terminal cost and all real $L^2$ controls is derived here.
E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Springer (1998), §8.3, (8.37)–(8.41), pp. 372–374, for background on tracking.
