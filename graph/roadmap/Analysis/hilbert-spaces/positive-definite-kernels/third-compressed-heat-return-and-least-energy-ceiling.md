# The third compressed heat return and the least energy ceiling

Fix a finite-dimensional nonzero complex Hilbert space $P$ and a time $t>0$. An isometry $V:P\to\mathcal H$ marks the observed subspace of an otherwise unknown Hilbert space. An unknown nonnegative self-adjoint generator $A$, possibly unbounded, gives $S=e^{-tA}$. Suppose the two measured operators on $P$ are $C=V^*SV$ and $D=V^*S^2V$. Which operators $Z=V^*S^3V$ can follow, and how large must the generator's upper spectral bound be? The returns are not assumed to commute. In particular, cubing the first observation is not the same as taking the third.

**Pair test.** Reject non-Hermitian inputs. The necessary and sufficient conditions are

$$0<C\le I,\qquad C^2\le D\le C,\qquad \ker(C-D)=\ker(I-C).$$

Here $<$ means positive definite difference. The part $P_1=\ker(I-C)$ splits off: on it $D=Z=I$, with no cross blocks to $P_1^\perp$. On the remaining space, using the same letters for the restrictions, $0<C<I$. Set

$$G=D-C^2,\qquad L=DC^{-1}D,\qquad U=D-(C-D)(I-C)^{-1}(C-D).$$

**Third-return test.** On this remaining space the exact range is

$$L\le Z\le U,\qquad \ker(Z-L)=\ker G.$$

If the remaining space is zero there is nothing to test. The upper endpoint always occurs. When $G\ne0$ the lower endpoint is a limit but never occurs; more generally no boundary choice killing an extra direction of $Z-L$ is allowed. When $G=0$ the interval is a singleton. The exclusion matters even when unbounded generators are permitted: a heat operator may have spectrum accumulating at zero, but it cannot have a zero eigenvector.

**Dimension and energy.** Equivalently one can work on the full space $P\oplus P$, without first removing $P_1$. Form

$$H=\begin{pmatrix}I&C\\ C&D\end{pmatrix},\qquad J=\begin{pmatrix}C&D\\ D&Z\end{pmatrix}.$$

The triple test is $0\le J\le H$ and $\ker J=\ker H$. For a passing triple put $K=\operatorname{ran}H$ and let $T$ on $K$ be $H^{-1/2}JH^{-1/2}$, with inverses taken **only on $K$**. The least ambient dimension is $\operatorname{rank}H$; the least upper energy ceiling (the infimum of $M$ admitting a realization with $0\le A\le MI$) is

$$M_*(Z)=-t^{-1}\log\lambda_{\min}(T).$$

One finite realization attains both minima simultaneously. The upper third-return endpoint requires no larger ceiling than any other feasible third return for the same pair.

**Approaching an excluded face.** On $P_1^\perp$ suppose $R=\operatorname{ran}G\ne0$. Normalize the slack by setting $B=G_R^{-1/2}(Z-L)|_R G_R^{-1/2}$, where $G_R=G|_R$, and let $\delta=\lambda_{\min}(B)$. For a fixed feasible pair and $0<\delta\le1$,

$$\log(1/\delta)\ \le\ tM_*(Z)\ \le\ \log(1/\delta)+\log\!\frac{(1+\|C^{-1}G^{1/2}\|)^2}{\lambda_{\min}(C)}.$$

The constant here uses the reduced $C$. In particular the coefficient of $\log(1/\delta)$ in $tM_*(Z)$ is exactly one (in $M_*(Z)$ it is $1/t$) as the normalized least slack vanishes; such approaches occur for every pair with $R\ne0$.

## Depends on

- [Compression of an operator to a subspace](../../operator-theory/eigenvalue-inequalities/cauchy-interlacing-theorem/compression.md): the observed operators are compressions identified with $P$ by $V$. All inequalities are in the order of Hermitian quadratic forms. The energy ceiling is optimized over possible hidden spaces as well as possible generators, rather than being an upper bound on all realizations.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): defines $S=e^{-tA}$ for a possibly unbounded nonnegative self-adjoint $A$, and the order $0\le A\le MI$ used for the energy ceiling.

## Expansion

A good expansion links pages for:

- The order of Hermitian forms (Loewner order) on a finite-dimensional complex Hilbert space.
- Positivity and injectivity of $e^{-tA}$ for a nonnegative self-adjoint $A$, and $e^{-tA}\ge e^{-tM}I$ when the spectrum of $A$ lies in $[0,M]$.
- The Schur-complement test for positivity of a Hermitian $2\times2$ block form with an invertible corner, with the kernel of the form.
- Realization of a positive semidefinite block matrix as a Gram matrix by the columns of its square root.
- Monotonicity of the least eigenvalue of a Hermitian operator in the order of forms (Rayleigh quotient).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=115), AMS Graduate Studies in Mathematics 157 (2014), §3.1, (3.26) and Theorem 3.2, (3.29)–(3.33), printed pp. 103–105, for the domains, norms, adjoints and products of spectral multipliers. The main result is derived here.
