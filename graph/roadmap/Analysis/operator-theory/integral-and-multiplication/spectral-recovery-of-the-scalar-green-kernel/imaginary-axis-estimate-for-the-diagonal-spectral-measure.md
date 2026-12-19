# Imaginary-axis estimate for the diagonal spectral measure

**Lemma.** Let $A$ be a real separated self-adjoint realization of $-u''+qu$ in $L^2((a,b),dx)$, where $q$ is real and locally integrable and $a$ is finite and regular. Impose $\cos\alpha\,u(a)-\sin\alpha\,u'(a)=0$ at $a$, with $0\le\alpha<\pi$. For real energy $\lambda$, let $s_\alpha(\lambda,\cdot)$ solve $-u''+qu=\lambda u$ with left data $(\sin\alpha,\cos\alpha)$, in the order value and spatial derivative. Let $\mu_\alpha$ be the scalar spectral measure for which the unitary transform $U:L^2((a,b),dx)\to L^2(\mathbb R,d\mu_\alpha)$ carries $A$ to multiplication by $\lambda$ and is given on compactly supported $f\in L^2((a,b),dx)$ by

$$(Uf)(\lambda)=\int_a^b s_\alpha(\lambda,y)f(y)\,dy.$$

For each fixed $x\in(a,b)$, define $d\nu_x(\lambda)=|s_\alpha(\lambda,x)|^2\,d\mu_\alpha(\lambda)$. Its imaginary-axis Poisson integral satisfies

$$\int_{\mathbb R}\frac{t}{\lambda^2+t^2}\,d\nu_x(\lambda)=O(t^{-1/2})\qquad(t\to+\infty).$$

For $z\in\mathbb C\setminus\mathbb R$, let $G(z,x,y)$ be the continuous Green kernel of $(A-z)^{-1}$ constructed from the endpoint solutions. Normalize $u_a$ by the left data $(\sin\alpha,\cos\alpha)$ and choose the right solution $u_b$ satisfying the right condition and square integrable near $b$, scaled so that $W(u_b,u_a)=1$, where $W(f,g)=fg'-f'g$. Thus $G(z,x,y)=u_a(z,\min(x,y))u_b(z,\max(x,y))$. Its diagonal has the representation

$$G(z,x,x)=\operatorname{Re}G(i,x,x)+\int_{\mathbb R}\left(\frac{1}{\lambda-z}-\frac{\lambda}{1+\lambda^2}\right)\,d\nu_x(\lambda),$$

with $\int_{\mathbb R}(1+\lambda^2)^{-1}\,d\nu_x(\lambda)<\infty$. Taking imaginary parts at $z=it$ for $t>0$ gives the Poisson integral above. The diagonal bound $G(it,x,x)=O(t^{-1/2})$ as $t\to+\infty$ then gives the estimate.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Canonical Green kernel from endpoint solutions](../square-integrable-kernels/diagonal-green-kernel-tests/canonical-green-kernel-from-endpoint-solutions.md): this fixes the pointwise representative used on the diagonal.

## Proof depends on

- [High-energy asymptotics of the Weyl coefficient](high-energy-asymptotics-of-the-weyl-coefficient.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.3, Green kernel and spectral coordinates (9.57)–(9.59), p. 236, and Theorem 9.17, p. 237; §9.4, diagonal integral representation in the proof of Lemma 9.19, p. 239, and diagonal case of Corollary 9.20, (9.81), p. 240.
