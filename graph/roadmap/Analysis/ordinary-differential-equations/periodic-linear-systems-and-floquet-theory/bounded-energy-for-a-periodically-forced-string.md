# Bounded energy and periodic response for a periodically forced Dirichlet string

The infinite-dimensional period map of a Dirichlet string acts mode by mode, but boundedness of the full energy requires a summability condition across modes. Fix $L,c,P>0$ and let $F$ be a real $P$-periodic forcing in $L^2((0,P)\times(0,L))$ over one period. Consider $u_{tt}=c^2u_{xx}+F$ with zero displacement at both ends, in the finite-energy state space $H_0^1(0,L)\times L^2(0,L)$. Let $F_n$ denote the coefficients in $e_n(x)=\sqrt{2/L}\sin(n\pi x/L)$. Write

$$
 \omega_n=cn\pi/L,\qquad z_n=e^{i\omega_n P},\qquad b_n=\int_0^P e^{i\omega_n(P-s)}F_n(s)\,ds.
$$

A state is a pair $(u,v)\in H_0^1(0,L)\times L^2(0,L)$, with $v$ standing for $u_t$. Its energy is $E=\frac12\int_0^L(v^2+c^2u_x^2)\,dx$, and $u_n$, $v_n$ denote the coefficients of $u$, $v$ in the basis $(e_n)$. Solutions are mild solutions, given mode by mode by the variation-of-constants formula for $u_n''+\omega_n^2u_n=F_n$: a solution is a family of states $(u(t),v(t))$, $t\ge0$, such that for every $n$ and every $t\ge0$

$$
 v_n(t)+i\omega_nu_n(t)=e^{i\omega_nt}\bigl(v_n(0)+i\omega_nu_n(0)\bigr)+\int_0^te^{i\omega_n(t-s)}F_n(s)\,ds.
$$

A state is $P$-periodic when the solution starting from it takes the same state at times $t$ and $t+P$ for every $t\ge0$. Call $z_n$ the multiplier of mode $n$.

A solution with energy bounded for all $t\ge0$ exists if and only if a $P$-periodic finite-energy state exists. Either condition is equivalent to

$$
 b_n=0\quad(z_n=1),\qquad \sum_{n:\,z_n\ne1}\frac{|b_n|^2}{|1-z_n|^2}<\infty.
$$

When these hold, every finite-energy solution is bounded, though it need not be periodic. For **every** irrational $cP/(2L)$ there is a real forcing of the stated class for which no solution has bounded energy, even though no individual multiplier equals one.

## Depends on

- [Sobolev space $H^1_0(U)$](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [The sine Hilbert basis of $L^2([0, 1])$](../boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md), rescaled to $(0,L)$ for the basis $(e_n)$.
- [Monodromy matrix, Floquet multipliers and Floquet exponents](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md), for the multiplier $z_n$ of the unforced modal oscillator.

## Proof depends on

- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)

## Expansion

- The energy identity in sine coefficients: for $u\in H_0^1(0,L)$, $\|u_x\|_2^2=\sum_n(n\pi/L)^2u_n^2$, and every real sequence with $\sum_nn^2u_n^2<\infty$ is the coefficient sequence of some $u\in H_0^1(0,L)$.
- Existence and uniqueness of the mild solution from each state, and the one-period map $w\mapsto(z_nw_n+b_n)_n$ in the coordinates $w_n=v_n+i\omega_nu_n$.
- Cesàro means: for $|z|=1$, $z\ne1$, the averages of $|1-z^k|^2$ over $0\le k<K$ tend to $2$.
- Dirichlet's approximation theorem: for real $\alpha$ and $Q\ge1$ some $1\le n\le Q$ has $n\alpha$ within $1/Q$ of an integer.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=224), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.2.2, (6.2.14)–(6.2.15), printed pp. 214–215, for the homogeneous separated wave modes and their superposition. The main result is derived here.
