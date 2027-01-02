# Scalar spectral transform of a Green kernel row

**Lemma (Teschl, §9.3, Lemma 9.15, first identity of (9.58), and (9.47)).** Let $A$ be a separated self-adjoint realization of $-u''+qu$ in $L^2((a,b),dx)$, where $q$ is real and locally integrable and the left endpoint $a$ is finite and regular. For $0\le\alpha<\pi$, impose $\cos\alpha\,u(a)-\sin\alpha\,u'(a)=0$ at $a$, and impose a separated boundary condition at $b$ if one is required. For real $\lambda$, let $s(\lambda,\cdot)$ solve $-s''+qs=\lambda s$ with left data $(s(\lambda,a),s'(\lambda,a))=(\sin\alpha,\cos\alpha)$.

Let $\mu$ be the scalar spectral measure for this normalization, so the unitary spectral transform $U:L^2((a,b),dx)\to L^2(\mathbb R,d\mu)$ acts on compactly supported $f$ by

$$ (Uf)(\lambda)=\int_a^b s(\lambda,y)f(y)\,dy. $$

For $z$ in the resolvent set of $A$, let $G(z,x,y)$ be the continuous kernel of $(A-zI)^{-1}$. For every $x\in(a,b)$, the row $G(z,x,\cdot)$ belongs to $L^2((a,b),dy)$ and satisfies

$$ \bigl(U[G(z,x,\cdot)]\bigr)(\lambda)=\frac{s(\lambda,x)}{\lambda-z} \qquad \text{for }\mu\text{-almost every }\lambda. $$

Equivalently, for fixed $x$, the cutoff integrals

$$ y\longmapsto\int_{[-R,R]}\frac{s(\lambda,x)s(\lambda,y)}{\lambda-z}\,d\mu(\lambda) $$

converge to $G(z,x,\cdot)$ in $L^2((a,b),dy)$ as $R\to\infty$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): in the scalar spectral representation, the resolvent acts by multiplication by $(\lambda-z)^{-1}$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.3, Lemma 9.15, (9.57) and the first identity in (9.58), p. 236; boundary data and scalar transform (9.44)–(9.47), p. 234; inverse cutoff convention in Lemma 9.13, (9.43), p. 232.
