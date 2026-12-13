# Recovering circle heat data from late intensity samples

This is an observability problem for a linear evolution, the circle heat equation, with a nonlinear output: the squared modulus of the temperature. On $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ with $d\mu=dx/(2\pi)$, let $u_f(t)$ be the solution of $u_t=\kappa u_{xx}$ from $f\in L^2(\mu;\mathbb C)$ with **known** $\kappa>0$. Let $S\subset\mathbb T$ have an accumulation point and let $t_j>0$ be any sequence tending to infinity. The observations are the exact point values $|u_f(t_j,x)|^2$ for every $j$ and $x\in S$.

Two initial data $f,g$ give the same observations **if and only if** there is a constant $\gamma$, $|\gamma|=1$, such that $g=\gamma f$ or $g=\gamma\overline f$ almost everywhere. The choice of conjugation and phase is global, not a separate choice at each angle or frequency. For real initial data the ambiguity is just one global sign, and already **one** positive-time snapshot on $S$ suffices within this real class. A single snapshot need not suffice for complex data even if observed on the entire circle.

Here is what the late samples identify in Fourier coordinates. With $a_n=\int f(x)e^{-inx}\,d\mu(x)$, they determine for all $n,m\in\mathbb Z$ the entries

$$
 H_{nm}=\tfrac12\big(a_n\overline{a_m}+\overline{a_{-n}}a_{-m}\big).
$$

These are the two-variable Fourier coefficients, in the basis $e^{inx}e^{-imy}$, of the real kernel $\operatorname{Re}(f(x)\overline{f(y)})$. They need not determine the unsymmetrized products. Even modulo the exact ambiguity, inversion from the supremum norm of the sampled intensities to the $L^2$ norm is discontinuous at the zero record.

## Depends on

- [Fourier series of a square-integrable function converge in L²](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md): expand $f$ in $e^{inx}$ with normalized arclength. Each heat coefficient is $a_ne^{-\kappa n^2t}$ by the separated time equation. The resulting $L^2$ solution tends to $f$ at time zero by controlling the square-summable Fourier tail. At a positive time it has a canonical continuous representative, so the point observations do not refer to arbitrary versions of an $L^2$ function.

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): at fixed $t>0$ the series $U_t(z)=\sum_n a_n e^{-\kappa n^2t}e^{inz}$ converges absolutely and uniformly on each horizontal strip of finite width. For $|\operatorname{Im}z|\le R$, Cauchy–Schwarz bounds the sum by $\|f\|_2(\sum_n e^{-2\kappa n^2t+2|n|R})^{1/2}$, which is finite even after multiplying summands by any fixed power of $|n|$. Thus this also gives classical heat solutions at positive times by differentiation.
- [Locally uniform limits of holomorphic functions are holomorphic](../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md): the strip convergence gives an entire periodic function. The function $U_t(z)\overline{U_t(\bar z)}$ is entire and equals the observed intensity on real arguments, even for nonreal initial data. Distinct points of $S$ can be lifted to a sequence accumulating at a finite real point. If two such functions agree on $S$, their difference vanishes identically: a first nonzero Taylor coefficient at the limit point would isolate its zero, and otherwise its Taylor expansion vanishes everywhere. Thus each sampled snapshot determines all spatial Fourier coefficients of the intensity by unique analytic continuation. This is uniqueness from exact point data, not a bounded continuation procedure.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): let $I_k(t)=\int |u_f(t,x)|^2 e^{-ikx}\,d\mu(x)$. Multiplying the absolutely convergent positive-time Fourier series gives

$$
 I_k(t)=\sum_{n-m=k}a_n\overline{a_m}e^{-\kappa (n^2+m^2)t}.
$$

For fixed $k$, $\sum_m|a_{m+k}a_m|\le\sum_m|a_m|^2$ by Cauchy–Schwarz. Group by the nonnegative integer $q=n^2+m^2$ and write $D_{kq}$ for the sum of the products in that group, zero for an empty group. These grouped coefficients are absolutely summable in $q$. Starting at $q=0$, recover them successively by

$$
 D_{kq}=\lim_{j\to\infty}e^{\kappa q t_j}\left(I_k(t_j)-\sum_{r<q}D_{kr}e^{-\kappa r t_j}\right).
$$

Indeed the remaining tail has factors $e^{-\kappa(r-q)t_j}\to0$ for $r>q$ and is dominated by the summable absolute coefficients. This extraction needs no arithmetic or spacing condition on the times. Within one group, $m=n-k$ gives $q=2(n-k/2)^2+k^2/2$. Thus starting from $(n,m)$ the only other possible ordered pair is $(-m,-n)$. If $m\ne-n$ the two are distinct and $H_{nm}=D_{kq}/2$. If $m=-n$ there is only one term, so $H_{nm}=D_{kq}$, **not** half the measured sum. This includes $n=m=0$. On the nonzero diagonal $n=m$, by contrast, the two terms give $|a_n|^2+|a_{-n}|^2$.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): the product $f(x)\overline{f(y)}$ is in $L^2(\mu\otimes\mu)$ and hence in $L^1$ on the probability space. Separate its two Fourier integrals by Fubini: its coefficient at $(n,-m)$ is $a_n\overline{a_m}$. Conjugating the kernel instead gives $\overline{a_{-n}}a_{-m}$ there. Averaging gives exactly $H_{nm}$ for the real part $K_f(x,y)$.
- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): these coefficients determine $K_f$ up to equality almost everywhere by applying Fourier completeness in the two variables in succession. To pass from this kernel to a single ambiguity, use the real orthonormal Fourier basis $h_l$ (one constant, and the normalized sines and cosines), and let $v_l=(\int h_l\operatorname{Re} f\,d\mu,\int h_l\operatorname{Im} f\,d\mu)\in\mathbb R^2$. The coefficient of $K_f$ against $h_l(x)h_s(y)$ is $v_l\cdot v_s$. Thus equal records give equality of the entire real Gram matrix with that of the corresponding vectors $w_l$ for $g$.

Send $\sum_l c_l v_l$ to $\sum_l c_l w_l$ for finite real sums. Equality of the Gram matrices preserves its squared norm, hence makes this map well-defined and isometric onto the span of the $w_l$. Complete orthonormal bases of the two spans to bases of $\mathbb R^2$ to extend it to one orthogonal transformation, including the rank-zero and rank-one cases. Real Fourier completeness gives $(\operatorname{Re}g,\operatorname{Im}g)=O(\operatorname{Re}f,\operatorname{Im}f)$ in $L^2$ for this same $O$. A real orthogonal map of the complex plane sends $1$ to some unit $\gamma$ and $i$ to either $i\gamma$ or $-i\gamma$; hence it is exactly one of the two asserted operations. Conversely both operations preserve every heat intensity since the heat evolution commutes with conjugation and constant scalar multiplication.

For real $f,g$, the heat profiles at any given $t_0>0$ are real on the circle. Equal sampled squares imply the entire product $(U_{t_0}-V_{t_0})(U_{t_0}+V_{t_0})$ is identically zero, where $V$ is the analytic profile for $g$. Either the first factor vanishes everywhere or it is nonzero on an open set, forcing the second factor to vanish there and hence everywhere. Every heat multiplier is nonzero, so the two initial functions are equal or negatives. For complex inputs, at that same $t_0$ the data $1$ and $e^{\kappa t_0}e^{ix}$ have terminal profiles $1$ and $e^{ix}$. Their intensities coincide, yet no global phase or conjugation identifies the inputs.

Finally $t_*=\inf_j t_j>0$, because the sequence is positive and tends to infinity. The unit-norm real functions $f_N=\sqrt2\cos(Nx)$ have sample suprema at most $2e^{-2\kappa N^2t_*}\to0$, while their distance to the orbit of zero is one. In the quotient metric $\inf_{|\gamma|=1}\min(\|g-\gamma f\|_2,\|g-\gamma\bar f\|_2)$ this proves discontinuity on the range, not just failure of a particular extraction formula.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5, (4.5.18)–(4.5.22), printed p. 162, for complex Fourier modes, their coefficients, Parseval and orthogonality; §6.1.1, (6.1.4)–(6.1.5), printed p. 209, for the time decay of separated heat modes. The intensity collision rule, reconstruction modulo phase and conjugation, single-snapshot distinction and instability are deductions here.
