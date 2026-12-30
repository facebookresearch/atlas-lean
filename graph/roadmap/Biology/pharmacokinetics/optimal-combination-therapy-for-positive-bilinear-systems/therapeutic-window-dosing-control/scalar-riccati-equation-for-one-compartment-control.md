# Hamiltonian formula for the scalar Riccati equation in one-compartment control

Let $T,k,V,q,r>0$ and $q_T\ge 0$. For the one-compartment dynamics with elimination rate $k$ and volume $V$, consider the scalar case $n=m=1$ of the finite-horizon regulator with coefficients $A=-k$, $B=1/V$, $Q=q$, $R=r$ and terminal weight $S=q_T$.

The terminal problem

$$P'=2kP+\frac{P^2}{rV^2}-q,\qquad P(T)=q_T$$

has a unique real $C^1$ solution on $[0,T]$, and $P(t)\ge 0$ throughout this interval. Let $X,\Lambda$ be the real solutions of the Hamiltonian system

$$X'=-kX-\frac{\Lambda}{rV^2},\qquad \Lambda'=-qX+k\Lambda,\qquad X(T)=1,\quad \Lambda(T)=q_T.$$

Then $X(t)\ne 0$ and $P(t)=\Lambda(t)/X(t)$ for every $t\in[0,T]$.

## Depends on

- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the regularity of $P$ on $[0,T]$.

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)
- [Product rule in integral form](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/add-integral-mul-add-integral.md)
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Background

- [Finite-horizon time-varying LQR trajectory tracking](../../../../Physics/classical-mechanics/robot-dynamics-and-control/finite-horizon-time-varying-lqr-trajectory-tracking.md): the matrix Riccati equation for a time-varying system.

## Sources

- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Springer (1998), §8.2, Theorem 37 and its proof, pp. 363–366, and the Hamiltonian system, (8.36) and Remark 8.2.10, pp. 370–371, <https://sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>. The result here is the scalar constant-coefficient case; the pharmacokinetic interpretation is not part of the source.
