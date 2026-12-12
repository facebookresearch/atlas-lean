# A bounded non-square-integrable solution on one tail detects essential spectrum

Let $q\in L^\infty(\mathbb R;\mathbb R)$ and consider the self-adjoint operator $A=-d^2/dx^2+q$ on $H^2(\mathbb R)\subset L^2(\mathbb R)$. Suppose $z\in\mathbb R$ and $-u''+qu=zu$ has a solution with $u,u'$ locally absolutely continuous. On one tail, either $(a,\infty)$ or $(-\infty,a)$, suppose that both $u$ and $u'$ are bounded but $\int |u|^2=\infty$ there. Then $z\in\sigma_{\rm ess}(A)$, where the essential spectrum omits isolated eigenvalues of finite multiplicity. No square integrability of the solution is required on the other tail.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): the operator domain requires the weak derivatives through order two to be square integrable; a compactly supported smooth cutoff times this solution is in that domain since $u^{\prime\prime}=(q-z)u$ almost everywhere.

## Proof depends on

- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md): construct unit vectors in the actual domain. On the chosen tail select successive disjoint compact intervals, each containing an inner interval on which $\int|u|^2\ge n^2$, and leave a unit margin on either end. This is possible since every further tail has infinite mass. Let $\chi_n$ equal one on the inner interval and taper smoothly to zero on the margins using translates of fixed cutoff profiles; their first two derivatives are bounded independently of $n$.
- [Fourier coefficients along an orthonormal sequence tend to $0$](../../../hilbert-spaces/weak-convergence-of-orthonormal-sequences/tendsto-inner-at-top-zero.md): $v_n=\chi_n u/\|\chi_n u\|_2$ have disjoint supports and unit norm, hence are weakly null. The residual before normalization is $-\chi_n^{\prime\prime}u-2\chi_n^\prime u^\prime$, supported on the two unit margins with uniformly bounded $L^2$ norm. Since $\|\chi_n u\|_2\ge n$, $\|(A-zI)v_n\|_2\to0$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../unbounded-self-adjoint-and-trace-class-operators.md): if $z$ were outside the spectrum or an isolated eigenvalue of finite multiplicity, a spectral projection $P=1_{(z-\delta,z+\delta)}(A)$ would have finite rank for some $\delta>0$. On its orthogonal complement the spectral theorem gives $\delta\|(I-P)v_n\|\le\|(A-zI)v_n\|$. Also $\|Pv_n\|\to0$, by testing against a finite orthonormal basis of the range of $P$. This contradicts $\|v_n\|=1$.

## Related topics

- [Singular sequences and the essential spectrum of a self-adjoint operator](../spectrum-of-self-adjoint-operators/singular-sequences.md): the bounded-operator singular-sequence criterion; the differential operator on this page is unbounded.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=185), AMS Graduate Studies in Mathematics 157 (2014), §6.4. The one-tail essential-spectrum criterion for a bounded potential is posed as an exercise in Problem 6.16, pp. 173–174 (cut off the solution and use disjoint supports). The essential spectrum and the singular Weyl criterion are given in (6.29)–(6.30) and Lemma 6.17, pp. 170–171. The proof above supplies the cutoff estimates and the needed direction of the criterion.
