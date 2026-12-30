# Linear equations for the offset and the feedback state

Fix real $T,k,V,q,r,D>0$ and $q_T,C_0\ge 0$, where $D$ is the constant target.
Let $P$ be the real $C^1$ solution on $[0,T]$ of

$$
P'=2kP+P^2/(rV^2)-q,\qquad P(T)=q_T.
$$

Write $a(t)=k+P(t)/(rV^2)$. The following pair of linear equations has exactly one pair of real
$C^1$ solutions $s,X$ on $[0,T]$:

$$
\begin{aligned}
s'&=a s+qD, &s(T)&=-q_T D,\\
X'&=-a X-s/(rV^2), &X(0)&=C_0.
\end{aligned}
$$

The same uniqueness holds among absolutely continuous pairs satisfying the equations
almost everywhere. The function $w=-(PX+s)/(rV)$ is continuously differentiable and
$X'=-kX+w/V$ throughout the interval, with one-sided derivatives at the endpoints.

## Depends on

- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Hamiltonian formula for the scalar Riccati equation in one-compartment control](scalar-riccati-equation-for-one-compartment-control.md)

## Proof depends on

- [Product rule in integral form](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/add-integral-mul-add-integral.md)
- The fundamental theorem of calculus for continuous functions.

## Expansion

Check the terminal sign of the offset against the shifted terminal cost. Compare the case
$q_T=0$ with the terminal convention in Sontag, §8.3.

## Sources

The equations with a shifted terminal cost and their solvability are derived here.
E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Springer (1998), §8.3, (8.37)–(8.41), pp. 372–374, for background on tracking.
