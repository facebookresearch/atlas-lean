# Two position movies determine a periodic mixed state with a noncharacter mask

On the circle with probability arclength $dx/(2\pi)$ let $e_k(x)=e^{ikx}$, $k\in\mathbb Z$. A mixed state is a positive trace-class operator $\Gamma$ on $L^2$ with trace one. In the first experiment evolve it by $U_t e_k=e^{-it k^2}e_k$ and record its position density $q_\Gamma(t,x)$ (at each time $t$, the density with respect to $dx/(2\pi)$ of the measure $E\mapsto\operatorname{tr}(\mathbf 1_EU_t\Gamma U_t^*)$, with $\mathbf 1_E$ acting by multiplication) for a whole period, using $dt/(2\pi)$ on $[0,2\pi]$. The second experiment starts from the **same** state, applies multiplication $M$ by a known measurable mask $m$ with $|m|=1$ almost everywhere, then records $q_{M\Gamma M^*}$. Both time and position are labeled. There are no momentum cutoff, smoothness, or finite kinetic-energy assumptions on the states.

One movie determines exactly the off-diagonal entries $\Gamma_{kl}=\langle e_k,\Gamma e_l\rangle$ ($k\ne l$) and the trace. Two states have the same movie precisely when their difference is diagonal in this basis and has zero trace. **The two movies identify every mixed state if and only if $m$ is not almost everywhere a unimodular constant times a single character $e_j$.** The missing diagonal $d_k=\Gamma_{kk}$ is recovered by a scalar convolution inversion. Write $\operatorname{off}(X)$ for $X$ with its diagonal in the basis $(e_k)$ removed, $p_j=|\widehat m(j)|^2$ with $\widehat m(j)=\int m\,\overline{e_j}\,dx/(2\pi)$, $Y=\operatorname{off}(M\Gamma M^*)-\operatorname{off}(M\operatorname{off}(\Gamma)M^*)$, which the two movies determine, and $z_k=\langle e_k,M^*YMe_k\rangle$. Then $\sum_kz_ke^{ik\theta}=\big(1-|\sum_jp_je^{ij\theta}|^2\big)\sum_kd_ke^{ik\theta}$ in $L^2$ of the circle, and for a noncharacter mask the factor vanishes at only finitely many $\theta\in[0,2\pi)$.

For two states $\Gamma,\widetilde\Gamma$ let $\epsilon$ be the sum of the $L^2(dt\,dx/(2\pi)^2)$ distances between their corresponding movies, before and after the mask. For each fixed noncharacter mask there is a finite constant $C_m$, independent of the states, such that

$$\|\Gamma-\widetilde\Gamma\|_{\rm HS}\le C_m\epsilon^{1/3}.$$

For each smooth noncharacter mask the exponent cannot be increased uniformly over all trace-one states. In the same class of masks there is no estimate of the trace-norm error by any uniform modulus tending to zero with $\epsilon$. Both obstructions already occur on pairs of finite-rank diagonal states. These are estimates for two actual full-period density movies, not for measurements of individual wave functions or for pointwise errors.

## Depends on

- [The trace-class ideal and its basis-independent cyclic trace](../../operator-theory/spectral-theory/trace-class-and-traces/trace-class-ideal-and-cyclic-trace.md)
- [Squared Hilbert–Schmidt norm of a matrix](../../operator-theory/compact-and-fredholm/hilbert-schmidt-operators/hs-norm-sq.md)
- [Fourier series of a square-integrable function converge in L²](../fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)

## Proof depends on

- [Spectral theorem for compact self-adjoint operators (range decomposition form)](../../operator-theory/spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md)

## Expansion

A good expansion links these prerequisites:

- The position-density movie of a self-adjoint trace-class operator on the circle, and its space-time Fourier coefficients: the entry $X_{kl}$ at frequency $(k-l,k^2-l^2)$ for $k\ne l$, and the trace at frequency $(0,0)$.
- A function in $L^1$ of the two-dimensional torus with all Fourier coefficients zero vanishes almost everywhere.
- The movie isometry $\|q_X\|_2^2=|\operatorname{tr}X|^2+\sum_{k\ne l}|X_{kl}|^2$.
- The diagonal of $M\operatorname{diag}(d)M^*$ is the convolution $p*d$, and $\|\operatorname{off}(M\operatorname{diag}(d)M^*)\|_{\rm HS}^2=\|d\|_2^2-\|p*d\|_2^2$.
- For a summable sequence $d$ on $\mathbb Z$, an integer $a\ne0$ and $H=\|d-\tau_ad\|_2$ with $(\tau_ad)_k=d_{k-a}$: $\|d\|_2\le(N-1)H/2+\|d\|_1/\sqrt N$ for every $N\ge1$.
- The trace norm and the Hilbert–Schmidt norm of a diagonal operator are the $\ell^1$ and $\ell^2$ norms of its diagonal (Teschl, Problem 6.8, printed p. 169).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=75), AMS Graduate Studies in Mathematics 157 (2014), §2.1, (2.1)–(2.2), printed p. 63, for pure-state position density and normalization; §2.2, example (2.39)–(2.40), printed p. 71, for the periodic first-derivative eigenmodes (the probability arclength here removes the Lebesgue-normalization factor in (2.40)); §5.1, Theorem 5.1(i), printed pp. 145–146, for the forward strongly continuous unitary group. The main result is derived here.
