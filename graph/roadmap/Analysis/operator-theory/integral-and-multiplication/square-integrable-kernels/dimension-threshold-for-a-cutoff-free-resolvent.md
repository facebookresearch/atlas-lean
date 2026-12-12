# Dimension threshold for a cutoff free resolvent

Let $H_0=-\Delta$ on complex $L^2(\mathbb R^d)$ with domain $H^2(\mathbb R^d)$, $d\ge1$. Fix $\kappa>0$ and a bounded Borel set $\Omega$ of positive Lebesgue measure. The operator

$$
T=\mathbf 1_\Omega(H_0+\kappa^2 I)^{-1}
$$

is compact in every dimension. It is Hilbert–Schmidt exactly when $d\le3$. In those dimensions its squared Hilbert–Schmidt norm is

$$
\|T\|_{\mathrm{HS}}^2=|\Omega|\begin{cases}
1/(4\kappa^3),&d=1,\\
1/(4\pi\kappa^2),&d=2,\\
1/(8\pi\kappa),&d=3.
\end{cases}
$$

The shape of the cutoff set does not enter the norm. This is a cutoff of the output on the whole space, not a resolvent with boundary conditions on $\Omega$.

## Depends on

- [Fourier realization of the negative Laplacian](../free-laplacian/fourier-realization-of-the-negative-laplacian.md): the spatial cutoff is multiplication by the indicator of $\Omega$, and the free resolvent is the Fourier multiplier with symbol $m(\xi)=(|\xi|^2+\kappa^2)^{-1}$.

## Proof depends on

- [Compactness of products of multiplication and Fourier multipliers](../free-laplacian/products-of-position-and-fourier-multipliers.md): both the spatial indicator and $m$ are bounded and vanish at infinity, which yields compactness without a restriction on $d$.
- [Fourier multiplier on its maximal $L^2$ domain](../free-laplacian/fourier-multiplier-on-its-maximal-domain.md): write $\mathcal F$ for the unitary transform with angular frequency and let $P_R$ be the orthogonal projection onto frequencies $|\xi|\le R$. As an operator from frequency space to position space, $TP_R\mathcal F^{-1}$ has kernel $(2\pi)^{-d/2}\mathbf 1_\Omega(x)e^{ix\cdot\xi}m(\xi)\mathbf 1_{|\xi|\le R}$. This follows by inverse transformation: a square-integrable input restricted to the frequency ball is integrable there.
- [Operators determined by square-integrable kernels](operators-and-kernel-norms.md): the truncated kernel is square integrable, so $\|TP_R\|_{\mathrm{HS}}^2=|\Omega|(2\pi)^{-d}\int_{|\xi|\le R}m(\xi)^2\,d\xi$; composing with a unitary changes no Hilbert–Schmidt norm. If $T$ were Hilbert–Schmidt, each of these norms would be bounded by its norm: extend an orthonormal basis of the range of $P_R$ by one of its kernel and sum the squared image norms. For large radius the radial integrand is comparable to $r^{d-5}$; its integral diverges for $d\ge4$, already logarithmically for $d=4$. For $d\le3$ the untruncated mixed kernel is itself square integrable and represents $T\mathcal F^{-1}$ by agreement on bounded-frequency inputs, which are dense. To evaluate its norm, rescale $r=\kappa t$; the radial integrals $\int_0^\infty t^{d-1}(1+t^2)^{-2}\,dt$ are $\pi/4,1/2,\pi/4$ for $d=1,2,3$, respectively (put $t=\tan u$). Multiplication by the sphere areas $2,2\pi,4\pi$ and the factor $|\Omega|(2\pi)^{-d}\kappa^{d-4}$ gives the three constants.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=213), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §7.3, (7.31)–(7.32), printed p. 198, and §7.4, Lemma 7.21, proof of (7.45) and the cutoff application (7.46), printed pp. 200–201. The proof of Theorem 10.2, printed p. 258, notes the low-dimensional square integrability of the free resolvent symbol. The sharp dimension test and the three norm constants above are deductions from the kernel norm identity (§6.3, (6.16), printed p. 164) applied to that symbol with an increasing frequency cutoff.
