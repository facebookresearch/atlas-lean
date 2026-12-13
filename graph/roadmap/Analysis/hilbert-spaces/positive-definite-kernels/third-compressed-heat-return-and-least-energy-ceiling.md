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

The constant here uses the reduced $C$. In particular the coefficient of $\log(1/\delta)$ is exactly one as the normalized least slack vanishes; such approaches occur for every pair with $R\ne0$.

## Depends on

- [Compression of an operator to a subspace](../../operator-theory/eigenvalue-inequalities/cauchy-interlacing-theorem/compression.md): the observed operators are compressions identified with $P$ by $V$. All inequalities are in the order of Hermitian quadratic forms. The energy ceiling is optimized over possible hidden spaces as well as possible generators, rather than being an upper bound on all realizations.

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): by the spectral calculus $S$ is a positive contraction. It is injective because $e^{-t\lambda}>0$ at every finite spectral value, so integrating its square against the probability law of any unit vector gives a strictly positive value. Necessity of $0<C\le I$ follows. The identity $D-C^2=V^*S(I-VV^*)SV$ gives $G\ge0$; $C-D=V^*S(I-S)V\ge0$. If $x\in\ker(C-D)$ then $S^{1/2}(I-S)^{1/2}Vx=0$, hence $SVx=Vx$ by injectivity. Conversely $Cx=x$ gives $(I-S)^{1/2}Vx=0$ and hence the same equality. In this case all powers fix $Vx$, so that every return fixes $x$ and, by self-adjointness, has no cross blocks from its orthogonal complement. For proposed pair data satisfying the displayed inequalities this decomposition already holds for $D$: $0\le G\le C-C^2$ makes $G$ vanish on $P_1$.
- [Feature map of a positive-definite kernel](exists-feature-map-of-is-pos-def-kernel.md): use the finite complex Gram construction. In a true model the columns $V,SV$ give Gram matrix $H$, and inserting $S$ in the inner products gives $J$. Thus $0\le J\le H$. A vector pair has zero $J$-form precisely when its column combination is killed by $S^{1/2}$, hence precisely when that combination is zero, proving equality of kernels. This also gives the dimension lower bound from the rank of the column span.

Conversely suppose the full triple passes. The inequalities imply $H\ge0$ and that $J$ kills $\ker H$ and maps into $K$. Let $W_0,W_1:P\to K$ be the two blocks of columns of $H^{1/2}$. They jointly span $K$, have Gram matrix $H$, and $W_0$ is isometric. The operator $T$ in the statement satisfies $0<T\le I$ on $K$ by the kernel condition. Its matrix of forms $[W_i^*T W_j]_{i,j=0}^1$ is exactly $J$. In particular $TW_0=W_1$: test the difference against both column ranges and use that the first block column of $J$ is the second of $H$. Consequently $W_0^*T^2W_0=D$ and $W_0^*T^3W_0=W_1^*TW_1=Z$. Taking $V=W_0$ and $A=-t^{-1}\log T$ gives a finite nonnegative generator of precisely the claimed dimension.

If an ambient model has $A\le MI$, then $S\ge e^{-tM}I$ by spectral calculus. Its two sets of columns give $J\ge e^{-tM}H$, i.e. $T\ge e^{-tM}I$ on $K$. The finite construction attains equality at the least eigenvalue of $T$, proving the ceiling formula. Increasing $Z$ in the feasible order increases $J$ at fixed $H$ and hence increases the least eigenvalue of $T$.
- [Schur complement of a positive-definite block matrix is positive definite](../../../LinearAlgebra/positive-definite-matrices/positive-definiteness-of-schur-complements/schur-complement-pos-def.md): we verify the Schur-complement tests directly, also in the singular complex case. On $P_1^\perp$, where $C$ and $I-C$ are invertible, complete the square in the first variable of $J$ and $H-J$. This gives $J\ge0$ exactly when $Z-L\ge0$ and $H-J\ge0$ exactly when $U-Z\ge0$. For the second form, the upper-left block is $I-C$, the off-diagonal block $C-D$, and the lower-right block $D-Z$. The first form has kernel consisting of $(-C^{-1}Dv,v)$ for $v\in\ker(Z-L)$; the kernel of $H$ consists of $(-Cv,v)$ for $v\in\ker G$. When $Gv=0$ these two first coordinates agree. Thus under the inequalities the kernel equality in the triple test is exactly the one in the third-return test. Restoring the removed identity sector adds identical blocks to $J$ and $H$ on its two copies, so it introduces no new condition.

To finish the sufficiency of the *pair* criterion, write $H_c=C(I-C)$. On the reduced space $0\le G<H_c$, since $H_c-G=C-D$ is strictly positive there. Expanding the ordered factors gives

$$U-L=G-G H_c^{-1}G.$$

Indeed in $D=C^2+G$ the terms linear in $G$ in the two Schur complements give net $G$, and their quadratic terms give $-G((I-C)^{-1}+C^{-1})G$. No commutation with $G$ is used. The squared norm of $H_c^{-1/2}G^{1/2}$ is strictly less than one by $H_c^{-1/2}G H_c^{-1/2}<I$. Thus $U-L$ is nonnegative with exactly the kernel of $G$, by factoring $G^{1/2}$ on both sides. Choosing $Z=U$ now passes the triple test and realizes the pair. The whole usual closed interval is obtained for positive contractions if the kernel equality is omitted; the same Gram construction then permits a noninjective $T$, which need not be a heat operator. For $G\ne0$ all $Z=L+\eta(U-L)$ with $0<\eta\le1$ pass and approach the excluded lower endpoint.

For the quantitative claim, $0\le Z-L\le U-L\le G$ implies $0<B\le I$ on $R$. In the reduced $H$-form quotient use $y=u+Cv$ and $z=G^{1/2}v$, which range over all of $P_1^\perp\oplus R$. The $H$-form is $\|y\|^2+\|z\|^2$. Since $C^{-1}D-C=C^{-1}G$, the $J$-form is

$$\|C^{1/2}(y+C^{-1}G^{1/2}z)\|^2+\langle z,Bz\rangle.$$

Its smallest Rayleigh quotient relative to the $H$-form is at most $\delta$: choose a unit least-eigenvalue vector of $B$ and cancel the first term by choosing $y$. It is at least $\min(\lambda_{\min}(C),\delta)/(1+\|C^{-1}G^{1/2}\|)^2$, since the inverse shear $(y,z)\mapsto(y-C^{-1}G^{1/2}z,z)$ has norm at most the indicated unsquared denominator. Both $\lambda_{\min}(C)$ and $\delta$ are at most one, so their minimum is at least their product. The identity sector contributes only eigenvalue one on its quotient, leaving the bounds unchanged. Taking negative logarithms proves the claimed estimate. In the path $L+\eta(U-L)$ the least normalized slack is $\eta$ times a fixed positive number, giving the asserted divergence rather than just a formal upper bound. If $G=0$ there is no such direction: $SV=VC$ in every realization and $Z=C^3$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=115), AMS Graduate Studies in Mathematics 157 (2014), §3.1, (3.26) and Theorem 3.2, (3.29)–(3.33), printed pp. 103–105, for the domains, norms, adjoints and products of spectral multipliers. The finite-port pair and third-return tests, kernel exclusions, optimal dimension and energy bound, and boundary blow-up estimates are deductions here.
