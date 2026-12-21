# Block rescaling of stochastic approximation

Consider the Borkar-Meyn recursion with (A1), (A2) and either (TS) or (BS). Set $t_n=\sum_{i=0}^{n-1}a_i$, with $t_0=0$. For a fixed $T>0$, start at $m_0=0$ and define

$$
T_j=t_{m_j},\qquad m_{j+1}=\min\{n:t_n>T_j+T\},\qquad r_j=\max\{1,\|X_{m_j}\|\}.
$$

For $m_j\le n<m_{j+1}$ the rescaled iterate and noise are $\widetilde X_n=X_n/r_j$ and $\widetilde M_{n+1}=M_{n+1}/r_j$. Write

$$
\xi_n=\sum_{i=0}^{n-1}a_i\widetilde M_{i+1}\qquad(n\ge 1).
$$

On $[T_j,T_{j+1}]$ let $\varphi_j$ interpolate linearly between the values $X_n/r_j$ at $t_n$ for $m_j\le n\le m_{j+1}$, including the last point with the same divisor $r_j$.
On $[T_j,T_{j+1})$ put $\varphi=\varphi_j$ and let $\widehat\varphi$ solve

$$
\dot x=h_{r_j}(x),\qquad x(T_j)=X_{m_j}/r_j.
$$

At a shared endpoint use the new block for both paths and the old block for their left limits.

## Depends on

- [Borkar-Meyn hypotheses for synchronous stochastic approximation](borkar-meyn-hypotheses.md)
- [Forward solution of an autonomous ODE](../../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-forward-solution.md)

## Proof depends on

- [Global existence and uniqueness for globally Lipschitz ODEs](../../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md)

## Sources

- V. S. Borkar and S. P. Meyn, [*The O.D.E. Method for Convergence of Stochastic Approximation and Reinforcement Learning*](https://faculty.eng.ufl.edu/meyn/wp-content/uploads/sites/671/archive/spm_files/Papers_pdf/ode.pdf), SIAM Journal on Control and Optimization 38(2) (2000), 447-469, proof of Theorem 2.2, p. 450, for the time grid; §4.1, pp. 460-461, parts (a)-(b) and (4.1), for the paths; p. 462 before Lemma 4.5 for the rescaled variables and sums.
