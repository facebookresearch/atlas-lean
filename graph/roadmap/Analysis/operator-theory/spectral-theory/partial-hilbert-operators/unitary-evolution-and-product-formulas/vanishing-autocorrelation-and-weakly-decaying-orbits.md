# Vanishing autocorrelation and weak decay of a unitary orbit

Let $A$ be self-adjoint on a separable complex Hilbert space $H$, let $U(t)=e^{-itA}$, and let $\mu_x$ be the spectral measure of $x\in H$. Say $\mu_x$ is Rajchman if $\int_{\mathbb R}e^{-it\lambda}\,d\mu_x(\lambda)\to0$ as $t\to+\infty$. Then

$$\mu_x\text{ is Rajchman}\quad\Longleftrightarrow\quad \langle x,U(t)x\rangle\to0\quad\Longleftrightarrow\quad U(t)x\rightharpoonup0\qquad(t\to+\infty).$$

The vectors satisfying these conditions form a norm-closed complex linear subspace invariant under every $U(s)$, $s\in\mathbb R$. Weak decay refers to testing against each fixed vector, not to decay of the norm.

## Depends on

- [The unitary exponential of a self-adjoint operator](unitary-exponential-and-its-domain.md): $U(t)=e^{-itA}$ by spectral calculus is a unitary group.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the projection-valued measure $P_A$ of $A$, with $\mu_x(B)=\langle x,P_A(B)x\rangle$.
- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): the finite positive coefficient measure $\mu_x$ satisfies $\langle x,U(t)x\rangle=\int e^{-it\lambda}\,d\mu_x(\lambda)$.
- [Riesz representation theorem for Hilbert spaces](../../../../hilbert-spaces/riesz-representation-hilbert.md): weak convergence to zero is equivalent to $\langle w,U(t)x\rangle\to0$ for every fixed $w\in H$.

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md): in the multiplication model the factors $e^{-itf}$ have modulus one and multiply according to the group law. Thus testing against $U(s)x$ gives the autocorrelation at $t-s$, which tends to zero whenever the diagonal test does. The same holds for finite linear combinations of these vectors.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): the test error for $w-w_0$ is at most $\|w-w_0\|\|x\|$ uniformly in $t$. Hence testing extends to the closed span $K$ of the orbit.
- [Existence and uniqueness of the nearest point](../../../../hilbert-spaces/hilbert-projection-theorem/exists-unique-nearest-point-of-complete.md): in the underlying real Hilbert space project any $w$ to its nearest point $w_0$ in $K$. For $v\in K$, minimizing $\|w-w_0-av\|^2$ over real $a$ makes the real part of $\langle w-w_0,v\rangle$ vanish; using $iv$ gives the imaginary part. Thus $w-w_0$ pairs to zero with the whole orbit. The converse takes $w=x$. Linearity now follows by testing each orbit against fixed vectors. For $x_j\to x$ the uniform test error is at most $\|w\|\|x_j-x\|$, giving closedness. Finally $U(t)U(s)x=U(t+s)x$ gives invariance, also for negative $s$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=167), AMS Graduate Studies in Mathematics 157 (2014), §5.2, (5.12), p. 150 (Fourier transform of a coefficient measure), and Problem 5.9, (5.26)–(5.27), p. 155. The equivalence with weak decay and the claim that these vectors form a closed subspace invariant under every $U(s)$ are posed as an exercise in Problem 5.9, p. 155 (the equivalence in its hint), and are proved on this page.
