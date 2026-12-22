# Fourier samples as coefficients of a quasiperiodic cell sum

For a Schwartz function $u:\mathbb R\to\mathbb C$ (smooth, with $(1+|x|)^N|u^{(j)}(x)|$ bounded for every pair of nonnegative integers $N,j$), use the angular Fourier transform $C(\omega)=(2\pi)^{-1}\int_{\mathbb R}e^{-i\omega y}u(y)\,dy$. For $0\le k<1$, form the sum of translates

$$B(k,x)=\sum_{m\in\mathbb Z}e^{-2\pi i k m}u(x+2\pi m).$$

The function $e^{-ikx}B(k,x)$ is $2\pi$-periodic in $x$. Its $n$th Fourier series coefficient is precisely the sample of the line transform at $n+k$:

$$c_n(k)=\frac1{2\pi}\int_0^{2\pi}e^{-i(n+k)x}B(k,x)\,dx=C(n+k)\qquad(n\in\mathbb Z).$$

Consequently $\int_{\mathbb R}|u(x)|^2\,dx=2\pi\int_{\mathbb R}|C(\omega)|^2\,d\omega$. Here the integer indexes the Fourier series on one spatial cell; the fractional part $k$ fills the frequency interval between adjacent integers.

## Depends on

- [Fourier integral at an inverse continuous character](../continuous-character-fourier-integrals/fourier-integral.md): the forward Fourier character has negative phase; the definition here includes the displayed normalization.

## Proof depends on

- [Zak transform and unitarity](zak-transform-and-unitarity.md): Schwartz decay gives an absolutely uniformly convergent series on each closed spatial cell: use exponent $N=2$ to majorize the tails by a constant times $(1+|m|)^{-2}$. This is the Zak sum in rescaled spatial coordinates. Reindexing gives $B(k,x+2\pi)=e^{2\pi ik}B(k,x)$, so multiplication by $e^{-ikx}$ cancels the phase. Insert the translate series into $c_n(k)$ and integrate term by term by uniform convergence. On the $m$th term put $y=x+2\pi m$. Its phase factor outside the integral becomes $e^{2\pi i(n+k)m}e^{-2\pi ikm}=1$. The integration cells $[2\pi m,2\pi(m+1)]$ cover the line with overlaps of measure zero; their integrals sum absolutely and give $C(n+k)$.
- [Parseval's identity on the circle](../fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): at fixed $k$ apply circle Parseval to $e^{-ikx}B(k,x)$: $\int_0^{2\pi}|B(k,x)|^2\,dx=2\pi\sum_n|c_n(k)|^2$. Integrating this in $k\in[0,1]$ gives $2\pi\int_{\mathbb R}|C(\omega)|^2\,d\omega$ on the right, summing nonnegative terms over the frequency cells. On the left apply circle Parseval in the other variable: at fixed $x$, the Fourier coefficients of $B(\cdot,x)$ for the period-one circle are $u(x+2\pi m)$ at frequencies $-m$. Hence $\int_0^1|B(k,x)|^2\,dk=\sum_m|u(x+2\pi m)|^2$. Integrating this over $0\le x\le2\pi$ gives the spatial squared norm; the continuous bounded cell integrand permits interchanging the finite cell integrations.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=190), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.1.A, (5.1.A.2)–(5.1.A.6), printed pp. 180–181, and the coefficient and Plancherel computations on p. 182.
