# Reachable states and least control cost for an interval wave in one period

Let $L,c>0$ and $T=2L/c$. A string initially at rest is fixed at both ends and driven by one scalar input $h\in L^2(0,T;\mathbb R)$ with a fixed spatial profile $q\in L^2(0,L;\mathbb R)$:

$$
 u_{tt}=c^2u_{xx}+q(x)h(t),\qquad u(0,t)=u(L,t)=0,\qquad u(\cdot,0)=u_t(\cdot,0)=0.
$$

Inner products and squared norms in $L^2$ use unnormalized Lebesgue measure on $(0,L)$ and on $(0,T)$. Put $e_n(x)=\sqrt{2/L}\sin(n\pi x/L)$, $\omega_n=n\pi c/L$, and $q_n=\langle q,e_n\rangle$ for $n\ge1$. The solution is the energy solution from the zero state: in the basis $(e_n)$ its displacement $u(\cdot,t)=\sum_ny_n(t)e_n$ and velocity $u_t(\cdot,t)=\sum_n\dot y_n(t)e_n$ have the modal coefficients

$$
 y_n(t)=\frac{q_n}{\omega_n}\int_0^t\sin(\omega_n(t-s))h(s)\,ds,\qquad \dot y_n(t)=q_n\int_0^t\cos(\omega_n(t-s))h(s)\,ds,
$$

and the partial sums of these series converge, uniformly in $t\in[0,T]$, in the energy norm $\|(\sum_nb_ne_n,\sum_nw_ne_n)\|_E^2=\sum_n(\omega_n^2b_n^2+w_n^2)$. Let $(a_n,v_n)$ be the coefficients in the basis $(e_n)$ of a target displacement and velocity, in the modal energy space $\sum_n(\omega_n^2 a_n^2+v_n^2)<\infty$. The target is reachable at $T$ if some input $h\in L^2(0,T;\mathbb R)$ gives $y_n(T)=a_n$ and $\dot y_n(T)=v_n$ for every $n$. Write $J=\{n:q_n\ne0\}$. The target is reachable at $T$ if and only if both its coefficients vanish for every $n\notin J$ and

$$
 \sum_{n\in J}\frac{v_n^2+\omega_n^2a_n^2}{q_n^2}<\infty.
$$

The least cost $\int_0^T h(t)^2\,dt$ is $2/T$ times this sum. The unique minimizing control, up to equality almost everywhere, is the $L^2$ series

$$
 h_*(t)=\frac2T\sum_{n\in J}\frac{v_n\cos(\omega_n t)-\omega_n a_n\sin(\omega_n t)}{q_n}.
$$

For a spatially uniform input $q=1$, only odd modes are accessible, and the cost is $\frac{\pi^2}{4LT}\sum_{n\ {\rm odd}}n^2(v_n^2+\omega_n^2a_n^2)$ when this is finite and the even coefficients vanish. Odd support alone does not suffice: $a_n=0$ and $v_n=1/n$ on the odd indices, zero on the even ones, give a finite-energy but unreachable target.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the spaces of the input $h$ and the profile $q$.
- [The sine Hilbert basis of $L^2([0, 1])$](../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): rescaled to $(0,L)$, it is the basis $(e_n)$ in which coefficients are taken.

## Proof depends on

- [Duhamel's formula (variation of constants)](../../ordinary-differential-equations/duhamel-variation-of-constants.md)
- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)

## Related topics

- [The reachable set from zero is the range of the controllability Gramian](reachable-set-equals-range-of-the-gramian.md): gives a finite-dimensional Gramian range criterion. Here the infinite collection of moment constraints also imposes a weighted summability condition.

## Expansion

A good expansion links:

- A page stating that for $T>0$ the functions $\cos(2\pi ns/T)$ and $\sin(2\pi ns/T)$, $n\ge1$, are pairwise orthogonal in $L^2(0,T)$, each with squared norm $T/2$.
- A page stating that an orthonormal series with square-summable coefficients converges in a Hilbert space, its sum having those coefficients and squared norm equal to the sum of their squares.
- A page stating the modal energy solution of the forced Dirichlet string from rest, for square-integrable inputs, as defined in the statement.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=139), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.1, (4.1.1)–(4.1.3), printed p. 127, for the unforced Dirichlet string, Proposition 4.1.1, (4.1.9)–(4.1.10), printed p. 129, for the interval sine modes, and (4.1.13)–(4.1.17), printed pp. 130–131, for their free oscillations and initial coefficients. The main result is derived here.
