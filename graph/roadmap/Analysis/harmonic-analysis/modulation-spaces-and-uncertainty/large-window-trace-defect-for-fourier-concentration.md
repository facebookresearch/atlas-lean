# Large-window trace defect for Fourier concentration

Let the time window $E$ and the frequency window $B$ each be a nonempty finite union of bounded intervals of positive length on the line, with positive gaps between components. Use ordinary Lebesgue measure and the unitary angular-frequency Fourier transform. For $R>0$, let $T_R:L^2(E)\to L^2(RB)$ extend by zero, transform, and restrict to $RB=\{R\xi:\xi\in B\}$. Set $C_R=T_R^*T_R$. Its trace is $R|E||B|/(2\pi)$; the **trace defect** is $D_R=\operatorname{tr}(C_R-C_R^2)$.

For either window $W$, let $m_W$ be its number of components. Order its endpoints $x_i$ and give each left endpoint sign $\sigma_i=1$ and each right endpoint sign $\sigma_i=-1$. Put $c_W(a)=\sum_{i<j:\,x_j-x_i=a}\sigma_i\sigma_j$ for $a>0$. In the finite sums below $a,b$ run over positive endpoint distances of $E,B$, respectively, and $w_{ab}=c_E(a)c_B(b)$. Then

$$
 D_R=\frac1{\pi^2}\sum_{a,b}w_{ab}\,F(Rab),\qquad
 F(y)=\int_0^y\frac{1-\cos u}{u}\,du+y\int_y^\infty\frac{1-\cos u}{u^2}\,du.
$$

Write $\gamma=\lim_{n\to\infty}(\sum_{j=1}^n 1/j-\log n)$. The expansion through the first oscillatory correction is

$$
 D_R=\frac{m_E m_B}{\pi^2}\log R+K(E,B)
 -\frac1{\pi^2R^2}\sum_{a,b}\frac{w_{ab}\cos(Rab)}{(ab)^2}+\mathcal R_R,
$$

where

$$
 K(E,B)=\frac1{\pi^2}\sum_{a,b}w_{ab}(1+\gamma+\log(ab)),\qquad
 |\mathcal R_R|\le\frac{12}{\pi^2R^3}\sum_{a,b}\frac{|w_{ab}|}{(ab)^3}.
$$

The error bound holds for every $R>0$; it need not be uniform when endpoints coalesce. For $0<\tau<1$, the number $N_\tau(R)$ of eigenvalues of $C_R$ strictly above $\tau$, counted with multiplicity, satisfies

$$
 \left|N_\tau(R)-\frac{R|E||B|}{2\pi}\right|\le\frac{D_R}{\min(\tau,1-\tau)}.
$$

Thus the count differs from the leading volume term by $O_{E,B,\tau}(\log R)$ as $R\to\infty$. This is a count estimate, not an asymptotic for an individual eigenvalue.

## Depends on

- [Plancherel inner-product identity on $L^2$](../time-frequency-representations/plancherel-inner-product-identity.md): use $\widehat f(\xi)=(2\pi)^{-1/2}\int e^{-ix\xi} f(x)\,dx$ on integrable square-integrable inputs. Rescaling the ordinary-frequency convention by $\xi=2\pi w$ and the factor $(2\pi)^{-1/2}$ preserves the inner-product identity. Hence $T_R$ is a contraction and $0\le C_R\le I$.
- [Trace-class operators on an arbitrary Hilbert space](../../operator-theory/spectral-theory/trace-class-operators.md): for a positive compact operator the trace in an eigenbasis is the sum of its eigenvalues, including multiplicities. The finite kernel norms below give convergence, so the defect is also the sum of $\lambda(1-\lambda)$ over the eigenvalues.

## Proof depends on

- [Operators determined by square-integrable kernels](../../operator-theory/integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md): the kernel of $T_R$ is $(2\pi)^{-1/2}e^{-ix\xi}$ on $RB\times E$. It is square integrable, so $T_R$ is compact and the trace of $C_R$ is the squared Hilbert–Schmidt norm $R|E||B|/(2\pi)$: its eigenvalues are the squared singular values of $T_R$. The kernel of $C_R$ on $E\times E$ is $K_R(x-y)$, where

$$
 K_R(t)=\frac1{2\pi}\int_{RB} e^{it\xi}\,d\xi.
$$

This follows by integrating the two Fourier kernels; for $f\in L^2(E)$, Cauchy–Schwarz gives $\int_E |f|\le |E|^{1/2}\|f\|_2$, so the absolute double integral is bounded by $|RB|\,|E|^{1/2}\|f\|_2/(2\pi)$. Plancherel gives $\int_{\mathbb R}|K_R|^2=R|B|/(2\pi)$, since $K_R$ is $(2\pi)^{-1/2}$ times the inverse transform of $\mathbf1_{RB}$. Also $\operatorname{tr}(C_R^2)=\int_E\int_E |K_R(x-y)|^2\,dx\,dy$ by the same kernel norm identity, now for the self-adjoint $C_R$.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): write $v_E(t)=|E\cap(E-t)|$ and $h_E(t)=|E|-v_E(t)$. Changing the difference variable in the double integral yields

$$
 D_R=\int_{\mathbb R} h_E(t)|K_R(t)|^2\,dt=2\int_0^\infty h_E(t)|K_R(t)|^2\,dt.
$$

Both factors are even ($K_R(-t)=\overline{K_R(t)}$). The overlap $v_E$ is continuous and piecewise linear, being a finite sum of pairwise interval overlap lengths. For small $t>0$ it has slope $-m_E$. Away from endpoint distances its derivative is $\sum_j\sigma_j\mathbf1_E(x_j-t)$: differentiate the integrals of $\mathbf1_E$ between the translated endpoint pairs. At $a=x_j-x_i>0$ the decreasing argument crosses endpoint $i$, changing this slope by $-\sigma_i\sigma_j$. Simultaneous changes add. Thus $h_E(t)=m_Et+\sum_a c_E(a)(t-a)_+$ for $t\ge0$. For either window $\sum_a c_W(a)=-m_W$, by squaring $\sum_i\sigma_i=0$ and using $\sum_i\sigma_i^2=2m_W$. Consequently $h_E(t)=-\sum_a c_E(a)\min(t,a)$.
- [Band integral of a complex exponential is a sinc kernel](../../control-theory/sampled-data-systems/band-limited-signals-and-sampling/integral-cexp-band-eq-sinc.md): integrating the exponential over each frequency interval gives $K_R(t)=-(2\pi i t)^{-1}\sum_j\sigma_j e^{iR x_jt}$ for $t\ne0$, now using the endpoints of $B$. This is the translated and rescaled centered-interval transform. Multiplying by the conjugate pairs positive and negative differences into cosines. The diagonal contributes $2m_B$, so the same sign-sum identity gives

$$
 |K_R(t)|^2=-\frac1{2\pi^2t^2}\sum_b c_B(b)(1-\cos(Rbt)).
$$

Multiply the two finite sums in the defect integral. Each resulting integral converges absolutely, since $1-\cos(Rbt)=O(t^2)$ at zero and $\min(t,a)$ is bounded at infinity. Split it at $t=a$ and substitute $u=Rbt$ to obtain precisely $F(Rab)$. This proves the exact formula, including cancellations at equal distances.
- [The logarithmic moments of the exponential distribution, up to order four](../../special-functions/gamma-function/series-and-integrals-for-the-digamma-function/integral-log-pow-mul-exp-neg-two-three-f.md): we compute the constant rather than absorb it in a bounded term. Write $A(y)=\int_0^y(1-\cos u)\,du/u$. The tail integral of $\cos u/u$ converges by integration by parts. Hence $c_0=\lim_{y\to\infty}(A(y)-\log y)$ exists and, for every $y>0$,

$$
 A(y)=\log y+c_0+\int_y^\infty\frac{\cos u}{u}\,du.
$$

For $\varepsilon>0$ the exponential average $\int_0^\infty\varepsilon e^{-\varepsilon y}A(y)\,dy$ equals $\int_0^\infty e^{-\varepsilon u}(1-\cos u)\,du/u$ by exchanging nonnegative integrals. Use $(1-\cos u)/u=\int_0^1\sin(vu)\,dv$ and integrate first in $u$; exponential damping justifies the exchange absolutely. The result is $\int_0^1 v/(\varepsilon^2+v^2)\,dv=\tfrac12\log(1+\varepsilon^{-2})$. On the other hand the average of $A(y)-\log y-c_0$ tends to zero as $\varepsilon\downarrow0$: it is integrable on every bounded interval including at zero, and uniformly small on a sufficiently distant tail. The average of $\log y$ is $-\log\varepsilon+\int_0^\infty e^{-v}\log v\,dv$. Comparing the two averages gives $c_0=-\int_0^\infty e^{-v}\log v\,dv$.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): to identify that first logarithmic moment, integrate $(1-v/n)^{n-1}\log v$ on $(0,n)$ for integers $n\ge2$. Substitution $v=ns$ gives $\log n-H_n$, where $H_n=\sum_{j=1}^n 1/j$: indeed $-\log s=\int_s^1 dt/t$ gives $-\int_0^1 n(1-s)^{n-1}\log s\,ds=\int_0^1 [1-(1-t)^n]dt/t=H_n$ by the finite geometric sum. After extension by zero the integrands tend to $e^{-v}\log v$ and are bounded by $e^{-v/2}|\log v|$, integrable on $(0,\infty)$. Thus $c_0=\gamma$.

It follows from the formula for $A$ and the second integral in $F$ that

$$
 F(y)=\log y+\gamma+1+\int_y^\infty \cos u\,g_y(u)\,du,\qquad g_y(u)=u^{-1}-yu^{-2}.
$$

In particular $g_y(y)=0$: there is no oscillatory term of order $1/y$. Twice integrating by parts gives $-\cos(y)g_y'(y)-\int_y^\infty\cos u\,g_y''(u)du$ for the last integral, with $g_y'(y)=1/y^2$. A third integration bounds the remaining integral by $|g_y''(y)|+\int_y^\infty|g_y^{(3)}(u)|du$. The boundary term is $4/y^3$ and the integral is at most $\int_y^\infty(6/u^4+24y/u^5)du=8/y^3$. All boundary terms at infinity vanish. This proves $|F(y)-(\log y+1+\gamma-\cos(y)/y^2)|\le12/y^3$. Sum with weights $w_{ab}/\pi^2$ and use $\sum w_{ab}=m_E m_B$ to get the asserted expansion and its explicit remainder.
- [Spectral theorem for compact normal operators](../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md): in an eigenbasis of $C_R$, for $0\le\lambda\le\tau$ one has $\lambda\le\lambda(1-\lambda)/(1-\tau)$; for $\tau<\lambda\le1$ one has $1-\lambda\le\lambda(1-\lambda)/\tau$. Summing these inequalities for the discrepancy between $\mathbf1_{\{\lambda>\tau\}}$ and $\lambda$ proves the count bound. Only finitely many eigenvalues exceed the positive threshold by compactness. For fixed windows all the endpoint sums are fixed finite sums, so the exact expansion bounds $D_R$ by a constant times $\log R$ for $R\ge2$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=175), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §6.3, (6.11)–(6.16), printed pp. 163–164, for the square-integrable kernel norm identity; §7.1, (7.3), printed p. 187, and Theorem 7.5 and Lemma 7.6, printed p. 190, for the angular Fourier convention, its unitary extension and its integral realization on $L^1\cap L^2$. The finite-measure norm comparison used here with exponents $1$ and $2$ is posed as an exercise in Problem 0.36, printed p. 37. Computing the Fourier transform of the indicator of $(-1,1)$ is posed as an exercise in Problem 7.2(i), printed p. 194. The signed endpoint trace formula, large-window expansion with explicit remainder and spectral count estimate are deductions here.
