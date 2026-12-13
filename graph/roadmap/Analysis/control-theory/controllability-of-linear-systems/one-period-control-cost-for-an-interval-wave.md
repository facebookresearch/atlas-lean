# Reachable states and least control cost for an interval wave in one period

Let $L,c>0$ and $T=2L/c$. A string initially at rest is fixed at both ends and driven by one scalar input $h\in L^2(0,T;\mathbb R)$ with a fixed spatial profile $q\in L^2(0,L;\mathbb R)$:

$$
 u_{tt}=c^2u_{xx}+q(x)h(t),\qquad u(0,t)=u(L,t)=0,\qquad u(\cdot,0)=u_t(\cdot,0)=0.
$$

Put $e_n(x)=\sqrt{2/L}\sin(n\pi x/L)$, $\omega_n=n\pi c/L$, and $q_n=\langle q,e_n\rangle$ for $n\ge1$. Let $(a_n,v_n)$ be the sine coefficients of a target displacement and velocity, in the modal energy space $\sum_n(\omega_n^2 a_n^2+v_n^2)<\infty$. Write $J=\{n:q_n\ne0\}$. For the energy solution, this target is reachable at $T$ if and only if both its coefficients vanish for every $n\notin J$ and

$$
 \sum_{n\in J}\frac{v_n^2+\omega_n^2a_n^2}{q_n^2}<\infty.
$$

The least cost $\int_0^T h(t)^2\,dt$ is $2/T$ times this sum. The unique minimizing control, up to equality almost everywhere, is the $L^2$ series

$$
 h_*(t)=\frac2T\sum_{n\in J}\frac{v_n\cos(\omega_n t)-\omega_n a_n\sin(\omega_n t)}{q_n}.
$$

For a spatially uniform input $q=1$, only odd modes are accessible, and the cost is $\frac{\pi^2}{4LT}\sum_{n\ {\rm odd}}n^2(v_n^2+\omega_n^2a_n^2)$ when this is finite and the even coefficients vanish. Odd support alone does not suffice: $a_n=0$ and $v_n=1/n$ on the odd indices, zero on the even ones, give a finite-energy but unreachable target.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the spatial inner product and the squared norm of the control use unnormalized Lebesgue measure on their respective intervals. Reachability here is from the zero state, with a square-integrable temporal input.

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): rescale the sine basis to $(0,L)$. For a finite spatial sum the Dirichlet modes diagonalize $-c^2\partial_x^2$ with eigenvalues $\omega_n^2$. Projecting the force onto the $n$th mode gives $y_n^{\prime\prime}+\omega_n^2y_n=q_n h$, with both initial data zero. In the following modal construction, partial sums are taken in the energy norm specified above.
- [Duhamel's formula (variation of constants)](../../ordinary-differential-equations/duhamel-variation-of-constants.md): for a continuous input, variation of constants in each two-dimensional oscillator gives $(\omega_n y_n(t),y_n^\prime(t))=q_n\int_0^t(\sin(\omega_n(t-s)),\cos(\omega_n(t-s)))h(s)\,ds$. Its Euclidean norm is at most $|q_n|\sqrt T\|h\|_2$. Summing squared bounds over any tail and using $\sum q_n^2=\|q\|_2^2$ gives convergence uniformly in time in the energy norm, and the same estimate for differences of controls extends the formula to $L^2$ inputs by density. This defines the energy solution. At $T$ the cosine is unchanged by $s\mapsto T-s$ and the sine changes sign, since $\omega_nT=2\pi n$. Hence each $n\in J$ prescribes exactly the two time moments $\int_0^T h\cos(\omega_n s)\,ds=v_n/q_n$ and $\int_0^T h\sin(\omega_n s)\,ds=-\omega_n a_n/q_n$; outside $J$ the output is identically zero.
- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): over a full time period the positive-frequency cosines and sines are mutually orthogonal and each has squared norm $T/2$. Thus the prescribed moments require a squared norm at least the stated cost (apply orthogonal projection onto any finite set of these functions, then increase the set). If the series in the criterion converges, orthogonality gives convergence of $h_*$ in $L^2$ and the required moments term by term, so the lower bound is attained. Every other admissible control differs from $h_*$ by a function orthogonal to every prescribed sine and cosine and hence to $h_*$; its squared norm is the minimum plus the squared norm of that difference. Finally $q=1$ gives $q_n=\sqrt{2L}(1-(-1)^n)/(n\pi)$ by integration, yielding the odd-mode cost and the example.

## Related topics

- [The reachable set from zero is the range of the controllability Gramian](reachable-set-equals-range-of-the-gramian.md): gives a finite-dimensional Gramian range criterion. Here the infinite collection of moment constraints also imposes a weighted summability condition.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=139), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.1, (4.1.1)–(4.1.3), printed p. 127, for the unforced Dirichlet string, Proposition 4.1.1, (4.1.9)–(4.1.10), printed p. 129, for the interval sine modes, and (4.1.13)–(4.1.17), printed pp. 130–131, for their free oscillations and initial coefficients. The distributed forcing, one-period moment conditions, reachable set, and least-cost control are deductions here, not claims of those formulas.
