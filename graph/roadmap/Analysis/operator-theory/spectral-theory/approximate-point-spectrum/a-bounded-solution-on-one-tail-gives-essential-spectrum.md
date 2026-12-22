# A non-square-integrable solution with bounded $u$ and $u'$ on one tail detects essential spectrum

Let $q\in L^\infty(\mathbb R;\mathbb R)$. The operator $A=-d^2/dx^2+q$ on complex $L^2(\mathbb R)$ with domain $H^2(\mathbb R)$ is self-adjoint. Suppose $z\in\mathbb C$ and $-u''+qu=zu$ almost everywhere for a solution with $u,u'$ locally absolutely continuous. On one tail, either $(a,\infty)$ or $(-\infty,a)$, suppose that both $u$ and $u'$ are bounded but $\int |u|^2=\infty$ there. Then $z\in\sigma_{\rm ess}(A)$, where the essential spectrum is the spectrum with its isolated eigenvalues of finite multiplicity removed. No square integrability of the solution is required on the other tail.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): the operator domain requires the weak derivatives through order two to be square integrable; a compactly supported smooth cutoff times this solution is in that domain since $u^{\prime\prime}=(q-z)u$ almost everywhere.

## Proof depends on

- [Self-adjointness of the free Laplacian](../../integral-and-multiplication/free-laplacian/self-adjointness-of-the-free-laplacian.md): in dimension one $H_0=-d^2/dx^2$ is self-adjoint on $H^2(\mathbb R)$. Multiplication $M_q$ is bounded and self-adjoint because $q$ is real and essentially bounded. In the defining adjoint identity for $H_0+M_q$, move the bounded term to the other side: a representing vector for $y$ exists exactly when $y\in D(H_0^*)$, and then it is $H_0^*y+M_qy$. Thus $A^*=A$ on precisely $H^2(\mathbb R)$.
- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md): construct unit vectors in the actual domain. On the chosen tail select successive disjoint compact intervals, each containing an inner interval on which $\int|u|^2\ge n^2$, and leave a unit margin on either end. This is possible since every further tail has infinite mass. Let $\chi_n$ equal one on the inner interval and taper smoothly to zero on the margins using translates of fixed cutoff profiles; their first two derivatives are bounded independently of $n$.
- [Fourier coefficients along an orthonormal sequence tend to $0$](../../../hilbert-spaces/weak-convergence-of-orthonormal-sequences/tendsto-inner-at-top-zero.md): $v_n=\chi_n u/\|\chi_n u\|_2$ have disjoint supports and unit norm, hence are weakly null. The residual before normalization is $-\chi_n^{\prime\prime}u-2\chi_n^\prime u^\prime$, supported on the two unit margins with uniformly bounded $L^2$ norm. Since $\|\chi_n u\|_2\ge n$, $\|(A-zI)v_n\|_2\to0$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): for the unit cutoff vectors, self-adjointness gives $|\operatorname{Im}z|=|\operatorname{Im}\langle v_n,(A-zI)v_n\rangle|\le\|(A-zI)v_n\|\to0$, so $z$ is real. Now if $z$ were outside the spectrum or an isolated eigenvalue of finite multiplicity, a spectral projection $P=1_{(z-\delta,z+\delta)}(A)$ would have finite rank for some $\delta>0$. On its orthogonal complement the spectral theorem gives $\delta\|(I-P)v_n\|\le\|(A-zI)v_n\|$. Also $\|Pv_n\|\to0$, by testing against a finite orthonormal basis of the range of $P$. This contradicts $\|v_n\|=1$.

## Related topics

- [Singular sequences and the essential spectrum of a self-adjoint operator](../spectrum-of-self-adjoint-operators/singular-sequences.md): the bounded-operator singular-sequence criterion; the differential operator on this page is unbounded.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=185), AMS Graduate Studies in Mathematics 157 (2014), §6.4; for the solution-class convention, see §9.1, (9.1) and Theorem 9.1, pp. 217–218. Self-adjointness for a bounded real potential and the one-tail criterion for membership in the essential spectrum are posed as an exercise in Problem 6.16, pp. 173–174; the hint calls for disjointly supported cutoffs. The essential spectrum and the singular Weyl criterion are given in (6.29)–(6.30) and Lemma 6.17, pp. 170–171. The proof above supplies the cutoff estimates and the needed direction of the criterion.
