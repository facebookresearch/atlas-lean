# Large-window trace defect for Fourier concentration

Let the time window $E$ and the frequency window $B$ each be a nonempty finite union of bounded intervals of positive length on the line, with positive gaps between components. Use ordinary Lebesgue measure and the unitary angular-frequency Fourier transform, $\widehat f(\xi)=(2\pi)^{-1/2}\int e^{-ix\xi}f(x)\,dx$ on integrable square-integrable $f$, extended unitarily to $L^2$. For $R>0$, let $T_R:L^2(E)\to L^2(RB)$ extend by zero, transform, and restrict to $RB=\{R\xi:\xi\in B\}$. Set $C_R=T_R^*T_R$. Its trace is $R|E||B|/(2\pi)$; the **trace defect** is $D_R=\operatorname{tr}(C_R-C_R^2)$.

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

- [Plancherel inner-product identity on $L^2$](../time-frequency-representations/plancherel-inner-product-identity.md)
- [Trace-class operators on an arbitrary Hilbert space](../../operator-theory/spectral-theory/trace-class-and-traces/trace-class-operators.md)
- [Spectral theorem for compact normal operators](../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md)

## Proof depends on

- [Operators determined by square-integrable kernels](../../operator-theory/integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Band integral of a complex exponential is a sinc kernel](../../control-theory/transfer-functions-and-feedback/sampled-data-systems/band-limited-signals-and-sampling/integral-cexp-band-eq-sinc.md)
- [The logarithmic moments of the exponential distribution, up to order four](../../special-functions/gamma-function/series-and-integrals-for-the-digamma-function/integral-log-pow-mul-exp-neg-two-three-f.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

- The trace and Hilbert–Schmidt norm formulas for an integral operator.
- The overlap length of a finite union of intervals with a translate.
- Endpoint expansions of the frequency-window kernel.
- The cosine integral estimate with its remainder.
- The estimate relating a positive contraction’s trace defect to its eigenvalue count.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §7.1, (7.3), printed p. 187, for the angular Fourier convention, and Theorem 7.5 and Lemma 7.6, printed p. 190, for its unitary extension to $L^2$ and its integral form on $L^1\cap L^2$. The main result is derived here.
