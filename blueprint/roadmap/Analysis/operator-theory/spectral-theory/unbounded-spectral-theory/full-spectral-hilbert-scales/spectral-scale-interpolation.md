# Interpolation between full spectral levels

Suppose $T:H_\infty\to H_\infty$ has bounds $\|T\xi\|_{s_j}\le M_j\|\xi\|_{r_j}$ for $j=0,1$, with real $r_j,s_j$ and $M_j\ge0$. For $0\le\theta\le1$, put $r_\theta=(1-\theta)r_0+\theta r_1$ and $s_\theta=(1-\theta)s_0+\theta s_1$. Then $T$ extends $H^{r_\theta}\to H^{s_\theta}$ with norm at most $M_0^{1-\theta}M_1^\theta$, using $0^0=1$ at endpoints.

## Proof sketch

Compress to a finite spectral window and apply three-lines to $\Lambda^{s(z)}P_RTP_R\Lambda^{-r(z)}$. Imaginary powers are unitary, so its boundary bounds are the stated endpoint norms; the finite-window analytic function is bounded on the strip. The resulting bounds are uniform in the window. Test each fixed smaller window of $T\xi$, then let that window increase, to obtain the full target norm on smooth vectors. Density and completeness give the extension. This also proves local uniformity of scale bounds between two fixed level endpoints.

## Depends on

- [The full Hilbert scale of an invertible spectral operator](invertible-spectral-hilbert-scale.md)
- [Hadamard three-lines inequality in a normed complex space](../../../../banach-spaces/interpolation-of-banach-couples/complex-interpolation/three-lines.md)

## Proof depends on

- [Unitary spectral power shifts between scale levels](spectral-scale-power-shift.md)
- [Finite spectral windows for a compact-resolvent operator](../compact-resolvents/compact-resolvent-spectral-windows.md)
- [The spectral-integral norm identity](../spectral-integral-norm-identity.md)

## Sources

- Jöran Bergh and Jörgen Löfström, Interpolation Spaces: An Introduction, Springer, 1976 — [source edition](https://link.springer.com/book/10.1007/978-3-642-66451-9), Theorem 5.5.3 and its weighted analytic-function proof, p.120; p0=p1=2.
- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics 99, AMS, 2009, checked author edition — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Spectral window calculus, Theorems 3.1 and 6.6, pp.90–91,136.
