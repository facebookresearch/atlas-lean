# Spacing of trigonometric zeros under backward heat flow

Let $N\ge1$, $\kappa>0$, and let $f$ be a real trigonometric polynomial of degree exactly $N$ with $2N$ distinct zeros on the circle of length $2\pi$. Write $f=\sum_{k=0}^N H_k$, where $H_0$ is constant and $H_k(x)=a_k\cos(kx)+b_k\sin(kx)$ for $k>0$. The solution at elapsed **backward time** $s\ge0$ from this datum is

$$
 F(s,x)=\sum_{k=0}^N e^{\kappa k^2s}H_k(x),\qquad F_s=-\kappa F_{xx}.
$$

Its backward existence interval is all of $[0,\infty)$: the finite sum solves the equation at every finite $s$, and each harmonic coefficient is fixed by its scalar evolution equation. This asserts no well-posedness for general smooth data. All $2N$ zeros remain real and simple throughout this interval. In increasing real lifts $x_1(s)<\cdots<x_{2N}(s)<x_1(s)+2\pi$, they satisfy

$$
 x_i'=\kappa\sum_{j\ne i}\cot\!\left(\frac{x_i-x_j}{2}\right).
$$

Set $x_{2N+1}=x_1+2\pi$. Let $d_-(s)$ and $d_+(s)$ be the minimum and maximum of the gaps $x_{i+1}-x_i$, and put $g=\pi/N$. For every $s\ge s_0\ge0$,

$$
 0\le g-d_-(s)\le e^{-\kappa N(s-s_0)}(g-d_-(s_0)),\qquad
 0\le d_+(s)-g\le e^{-\kappa N(s-s_0)}(d_+(s_0)-g).
$$

The limiting regular polygon consists of the zeros $\xi_i$ of the **initial top harmonic** $H_N$, with corresponding cyclic labeling and lifts. If $H_N$ is the only nonzero harmonic, the zeros are stationary. Otherwise let $h<N$ be the largest index with $H_h\not\equiv0$ (allow $h=0$), and set $\omega=\kappa(N^2-h^2)$. Then

$$
 \lim_{s\to\infty}e^{\omega s}\big(x_i(s)-\xi_i\big)=-\frac{H_h(\xi_i)}{H_N'(\xi_i)},\qquad
 \lim_{s\to\infty} e^{\omega s}\max_i |x_i(s)-\xi_i|=\max_i\left|\frac{H_h(\xi_i)}{H_N'(\xi_i)}\right|>0.
$$

The first coefficient can vanish for individual zeros. The second formula gives the exact displacement rate for the configuration, not an assertion that every gap decays at that rate.

## Depends on

- [Trigonometric polynomials](trig-poly.md): the real Fourier sum here has frequencies $-N,\ldots,N$. Multiplying by $e^{iNx}$ gives an ordinary polynomial of degree $2N$ in $e^{ix}$, so the one-sided polynomial representation applies without changing real zeros or their multiplicities.
- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../convolutions-and-translates-on-the-circle/t.md): count roots modulo $2\pi$ once each, not twice at the cut. Successive lifts are continued continuously, with indices repeated by $x_{i+2N}=x_i+2\pi$. The positive gaps always sum to $2\pi$.

## Proof depends on

- [Implicit function theorem](../../../real-functions/multivariable-calculus/implicit-function-theorem.md): on any interval of simple real zeros the real implicit function theorem gives differentiable root curves. At a zero, differentiating $F(s,x_i(s))=0$ and using the backward heat equation gives $x_i^\prime=\kappa F_{xx}/F_x$. The finite modal expression follows by differentiating each harmonic twice, including the constant mode.
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md): while the $2N$ zeros are distinct, the polynomial $e^{iNx}F(s,x)$ in $e^{ix}$ has degree $2N$ with nonzero leading coefficient, and factors as a constant times $\prod_j(e^{ix}-e^{ix_j})$. In particular all its roots are precisely these simple roots. Using $e^{ix}-e^{iy}=2i e^{i(x+y)/2}\sin((x-y)/2)$ expresses $F$ as a nonzero factor independent of $x$ times $\prod_j\sin((x-x_j)/2)$. At $x_i$ the vanishing factor has nonzero first derivative and zero second derivative. The product rule therefore makes $F_{xx}/F_x$ twice the sum of the logarithmic derivatives of the other factors there, giving exactly the cotangent sum.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-theorem.md): compare the configuration $x_i$ with the one-step shift $y_i=x_{i+1}$, including $y_{2N}=x_1+2\pi$. The latter satisfies the same ODE by periodicity. Put $d_i=y_i-x_i$. For $j<i$ both $y_i-y_j$ and $x_i-x_j$ are in $(0,2\pi)$, and for $j>i$ both are in $(-2\pi,0)$. The segment between the two differences never crosses a cotangent pole. Since the derivative of $v\mapsto\cot(v/2)$ is $-\tfrac12\csc^2(v/2)$, subtraction gives $d_i^\prime=-\kappa\sum_{j\ne i}w_{ij}(d_i-d_j)$ with $w_{ij}\ge1/2$ (take the mean of $\tfrac12\csc^2(v/2)$ along that segment).

At a largest gap this yields $d_i^\prime\le-\kappa N(d_i-g)$, because $\sum_j(d_i-d_j)=2N(d_i-g)$. At a smallest gap it gives $d_i^\prime\ge\kappa N(g-d_i)$. The finite maximum and minimum are locally Lipschitz on the simple-root interval. At each time where such an extremum is differentiable its derivative equals that of an active gap, since their differentiable difference has a local extremum there. Multiplying the inequalities for $d_+-g$ and $g-d_-$ by $e^{\kappa Ns}$ and integrating proves the two estimates. In particular $d_-$ never falls below its strictly positive initial value. The velocities remain bounded as a result, since each lifted pair difference stays away from all cotangent poles modulo $2\pi$. At a putative finite endpoint of continuation all lifts would have finite limits, giving $2N$ separated zeros of the limiting polynomial by continuity. Its degree stays $2N$ in the ordinary polynomial representation, so none could be multiple. The implicit function theorem continues all curves, a contradiction. This proves global simplicity and the estimates for arbitrary $s_0$.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): the integration of the gap inequalities is valid across ties: locally Lipschitz extrema times the integrating factor are absolutely continuous on compact subintervals, so the sign of the almost-everywhere derivative implies monotonicity. To find the displacement rather than just bound the gaps, return to the finite Fourier expansion. After division by $e^{\kappa N^2s}$, the polynomial tends to $H_N$ uniformly with its first derivative. The zeros of $H_N$ are spaced by $g$ and are simple. Fix disjoint small arcs around them on which $H_N^\prime$ is bounded away from zero and the endpoints have opposite signs. For sufficiently large $s$ each has exactly one zero by uniform convergence and monotonicity there. Shrinking the arcs proves convergence to the corresponding $\xi_i$; the large-time labeling is consistent by continuity, and lifts may be chosen across the circle cut. In the purely top-harmonic case the normalized polynomial is unchanged.

Otherwise let $x_i=\xi_i+u_i$ on these arcs. The lower harmonics have uniform norm $O_f(e^{-\omega s})$ after normalization, as each has decay rate at least $\omega$ and their number is finite. The mean value theorem and the nonzero lower bound for $|H_N^\prime|$ on the arcs give $|u_i|\le C_f e^{-\omega s}$; the bound uses only the sum of lower-mode amplitudes and the lower bound for the top derivative on the chosen arcs. Evaluate the normalized sum at $x_i$ and multiply by $e^{\omega s}$. By differentiability, $e^{\omega s}H_N(x_i)=e^{\omega s}H_N^\prime(\xi_i)u_i+o(1)$; the $h$ term tends to $H_h(\xi_i)$ and all indices below $h$ tend uniformly to zero in this rescaling. This proves the first displacement limit. If $h>0$, its nonzero harmonic has just $2h<2N$ zeros in one period, hence it cannot vanish at all top zeros. If $h=0$, it is a nonzero constant. Taking the maximum over the finite list gives the second limit and its positivity.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=220), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.1.1, (6.1.6), printed p. 210, for the forward exponential decay of a separated heat mode on the interval, and §6.1.3(c), printed p. 212, for the periodic endpoint conditions. The backward polynomial flow, cotangent root equations, global gap estimates and first displacement asymptotics are deductions here.
