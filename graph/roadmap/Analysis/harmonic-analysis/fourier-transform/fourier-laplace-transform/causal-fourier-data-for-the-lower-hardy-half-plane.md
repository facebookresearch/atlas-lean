# Causal Fourier data for square-integrable slices in the lower half-plane

For a holomorphic function $F$ on $\operatorname{Im} z<0$, write $F_\eta(\xi)=F(\xi-i\eta)$ for $\eta>0$. Then $\sup_{\eta>0}\|F_\eta\|_{L^2(\mathbb R)}<\infty$ if and only if there is a unique $u\in L^2(\mathbb R)$ vanishing almost everywhere on $(-\infty,0)$ such that

$$
F(z)=\frac1{\sqrt{2\pi}}\int_0^\infty u(x)e^{-ixz}\,dx\qquad(\operatorname{Im}z<0).
$$

With this unitary angular-frequency convention, $\sup_{\eta>0}\|F_\eta\|_2=\|u\|_2$, and $F_\eta$ converges in $L^2$ to the Fourier transform of $u$ as $\eta\downarrow0$. No pointwise boundary trace or absolutely convergent integral on the real axis is assumed.

## Depends on

- [Fourier–Laplace transform](fourier-laplace.md): use negative phase and the angular variable rather than the cyclic variable; the factor $1/\sqrt{2\pi}$ makes the real-axis transform unitary.
- [Holomorphic function](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md): the analytic domain is the open lower half-plane; boundary values are treated separately in the norm of $L^2$.

## Proof depends on

- [The L² Fourier transform agrees with the Fourier integral on L¹ ∩ L²](../the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md): for a causal input, each $e^{-\eta x}u(x)$ is both integrable and square integrable. Cauchy–Schwarz also makes $x^je^{-\eta x/2}|u(x)|$ integrable on the positive half-line for each fixed $j$, permitting holomorphic differentiation locally inside the half-plane. Thus $F_\eta$ is the unitary Fourier transform of the damped input.
- [Cauchy–Goursat theorem for rectangles](../../../complex-analysis/cauchy-theory/contour-integrals-over-rectangles/boundary-integral-eq-zero.md): for the converse let $g_\eta$ be the inverse unitary Fourier transform of $F_\eta$. For $\phi\in C_c^\infty(\mathbb R)$ set $H(z)=(2\pi)^{-1/2}\int\phi(x)e^{ixz}\,dx$. On any fixed closed horizontal strip in the lower half-plane, integration by parts in $x$ gives rapid decay of $H$ as $|\operatorname{Re} z|\to\infty$, uniformly in height. Apply the rectangle theorem to $FH$ between heights $-\eta_1,-\eta_2$. The uniform slice bound makes the integral of $|F|^2$ over this strip finite. On each side one can therefore choose vertical edges going to infinity on which the vertical integrals of $|F|^2$ tend to zero. Cauchy–Schwarz on each edge makes its contribution vanish. Both horizontal integrals converge absolutely, so $\int F(\xi-i\eta)H(\xi-i\eta)\,d\xi$ is the same at both heights.
- [Plancherel inner-product identity on $L^2$](../../time-frequency-representations/plancherel-inner-product-identity.md): by Fourier duality (or Plancherel with a conjugated test), the common horizontal integral equals $\int g_\eta(x)e^{\eta x}\phi(x)\,dx$. Fixing one height therefore gives a locally square-integrable function $u$ with $g_\eta=e^{-\eta x}u$ almost everywhere for each $\eta>0$. Its weighted norms are uniformly bounded. On $x<-\delta$, their squares dominate $e^{2\eta\delta}\int_{x<-\delta}|u|^2$, forcing zero there as $\eta\to\infty$; take all positive rational $\delta$. On the positive half-line monotone convergence as $\eta\downarrow0$ now gives $\|u\|_2^2=\sup_{\eta>0}\|F_\eta\|_2^2$. The forward integral represents $F_\eta$ almost everywhere and hence everywhere by continuity at each positive depth. Fourier inversion on one slice gives uniqueness. Finally $e^{-\eta x}u\to u$ in $L^2$ by dominated convergence, proving the boundary assertion.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=202), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 5.2.B, Theorem 5.2.B.1, (5.2.B.4)–(5.2.B.5), printed p. 192, following (5.2.B.1) on p. 191. The negative sign in the Fourier phase and the slices below the real line specify the lower half-plane. The normalization is the unitary choice in §5.2.1, Theorem 5.2.2(iii), pp. 184–185. The compact-test contour argument justifies the support conclusion without assuming pointwise boundary values.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=202), AMS Graduate Studies in Mathematics 157 (2014), §7.1, Theorem 7.5 and Lemma 7.6, printed p. 190, for unitary Fourier inversion on square-integrable inputs and agreement with the integral for inputs in both $L^1$ and $L^2$.
