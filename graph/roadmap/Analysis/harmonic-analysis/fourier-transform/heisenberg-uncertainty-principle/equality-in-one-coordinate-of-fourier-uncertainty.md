# Equality in one coordinate of Fourier uncertainty

Fix a coordinate $j$ in $\mathbb R^n$, $n\ge1$, and let $a,b\in\mathbb R$. Write $s=x_j$ and $y$ for the remaining coordinates. For every complex Schwartz function $f$, with the unitary angular-frequency Fourier transform (phase $e^{-ip\cdot x}$),

$$
\|(x_j-a)f\|_2\,\|(p_j-b)\widehat f\|_2\ \ge\ \tfrac12\|f\|_2^2.
$$

A nonzero $f$ attains equality if and only if there is **one** $c>0$ and a nonzero Schwartz function $g$ of the transverse variables such that

$$
f(s,y)=e^{ibs-c(s-a)^2/2}\,g(y).
$$

For $n=1$, $g$ is a constant. For $n>1$ the transverse profile need not be Gaussian, but the width in the selected coordinate cannot depend on the transverse point. The zero function also gives equality.

## Depends on

- [$L^2$ Fourier transforms as limits of integrals over balls](../../time-frequency-representations/l2-fourier-transforms-as-limits-of-integrals-over-balls.md): the angular-frequency convention is $(2\pi)^{-n/2}\int e^{-ip\cdot x}f(x)\,dx$ on Schwartz functions; it preserves the $L^2$ norm.

## Proof depends on

- [Integration-by-parts identity for Heisenberg's inequality](schwartz-integral-sq-eq-neg-two-mul.md): apply the one-dimensional integration by parts in the $s$ variable to the real and imaginary parts of $e^{-ibs}f(s,y)$ after shifting the origin to $a$. Integrate over $y$; rapid decay justifies Fubini and removes the boundary terms. For $u=(s-a)f$ and $v=(\partial_s-ib)f$ the identity is $2\operatorname{Re}\int\overline u v=-\|f\|_2^2$.
- [Plancherel inner-product identity on $L^2$](../../time-frequency-representations/plancherel-inner-product-identity.md): integration by parts in the Fourier integral gives $\widehat v=i(p_j-b)\widehat f$, so $\|v\|_2$ equals the frequency factor. Equivalently, in the cycles-per-unit-length convention of the linked identity put $p=2\pi\xi$ and multiply the Fourier integral by $(2\pi)^{-n/2}$.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): bounding the negative real part by $\|u\|_2\|v\|_2$ gives the inequality. For $f\ne0$ neither norm vanishes by the identity. With $c=\|v\|_2/\|u\|_2$, expansion gives $\|v+cu\|_2^2=2c(\|u\|_2\|v\|_2-\|f\|_2^2/2)$. Equality thus makes $v=-cu$ everywhere, since both sides are continuous. For each fixed $y$ this scalar differential equation says $e^{-ibs+c(s-a)^2/2}f(s,y)$ is constant in $s$. Its value at $s=a$ is Schwartz in $y$ by restriction of the Schwartz seminorm bounds. The same $c$ works for every slice because it is the ratio of the two global norms.
- [The Gaussian is a Schwartz function](../../../distributions/schwartz-space/gaussian-mem-schwartz.md): conversely, translation, rescaling and multiplication by $e^{ibs}$ preserve the one-dimensional Gaussian’s rapid decay with all derivatives. Its product with any transverse Schwartz function is Schwartz. Differentiation gives $v=-cu$, so both the integration-by-parts identity and the norm product give equality.

## Related topics

- [Minimum uncertainty and free spreading of a Gaussian packet](../../../../Physics/quantum-theory-and-statistics/uncertainty-and-exchange/minimum-uncertainty-and-free-gaussian-spreading.md): in one spatial dimension there is no transverse factor; this page also follows the packet in time.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=205), AMS Graduate Studies in Mathematics 157 (2014), §7.1, Theorem 7.11 and proof, (7.18), printed p. 193; Fourier conventions (7.3)–(7.4), pp. 187–188. The theorem states the inequality. The full one-coordinate equality classification follows by keeping the equality condition in its proof; compare the isotropic packets in §8.1, (8.12)–(8.13), p. 209.
