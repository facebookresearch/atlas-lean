# Uniform $L^p$ bounds at positive heights control the Herglotz measure

Let $F$ be holomorphic with positive imaginary part on the open upper half-plane. Let $\mu$ be its positive Borel representing measure on $\mathbb R$: for real $a$, $b\ge0$ and $\int (1+t^2)^{-1}\,d\mu(t)<\infty$,

$$F(z)=a+bz+\int_{\mathbb R}\left(\frac1{t-z}-\frac{t}{1+t^2}\right)d\mu(t).$$

Suppose $1<p\le\infty$ and $C<\infty$ satisfy

$$\|x\mapsto\operatorname{Im}F(x+iy)\|_{L^p(\mathbb R,dx)}\le\pi C\qquad\text{for every }y>0.$$

Then $d\mu(x)=g(x)\,dx$ for a nonnegative density with $\|g\|_{L^p}\le C$. In particular the estimate controls the entire measure, not just the density of its absolutely continuous part.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the norm is for ordinary Lebesgue measure on the real line, and is the essential supremum at the endpoint.
- [Green's function and Poisson kernel of a half-space](../../../potential-theory/green-s-identities-and-green-s-functions/green-and-poisson-kernels-of-a-half-space.md): the planar half-space kernel is $P_y(s)=y/(\pi(s^2+y^2))$. Taking imaginary parts of the given representation yields $\pi^{-1}\operatorname{Im}F(x+iy)=by/\pi+\int P_y(x-t)\,d\mu(t)$.

## Proof depends on

- [Arctangent integral](../../cauchy-theory/contour-integrals-over-rectangles/integral-div-add-sq.md): $P_y$ has mass one, and its mass outside any fixed neighborhood of zero tends to zero by the arctangent formula. Thus $P_y*\varphi\to\varphi$ pointwise for every nonnegative continuous compactly supported test $\varphi$.
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md): Tonelli gives $\int(P_y*\varphi)\,d\mu=\int \varphi(x)(P_y*\mu)(x)\,dx$. Weighted finiteness makes $\mu$ locally finite and hence σ-finite.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): write $1/p+1/q=1$. Since $b\ge0$, the last integral is at most $C\|\varphi\|_q$; at $p=\infty$ simply bound the density of the height slice by $C$ after division by $\pi$.
- [Fatou's lemma](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md): Fatou along $y=1/j$ gives $\int\varphi\,d\mu\le C\|\varphi\|_q$. Applying this to $|\psi|$ bounds the functional $\psi\mapsto\int\psi\,d\mu$ on all real continuous compactly supported tests.
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): $q<\infty$, so the bounded functional extends uniquely from the tests to $L^q(dx)$. Nonnegative approximations (take absolute values) preserve its positivity.
- [The integral representation of the dual of $L^p$ for $1<p<\infty$](../../../../MeasureTheory/lp-spaces/duality-of-lp-spaces/dual-lp-interior.md): when $1<p<\infty$, isometric duality represents the extension by some $g\in L^p$ of norm at most $C$. Positivity gives $g\ge0$ almost everywhere.
- [The dual of $L^1$ is $L^\infty$ for a σ-finite measure](../../../../MeasureTheory/lp-spaces/duality-of-lp-spaces/dual-of-l1/l1-dual-sigma-finite.md): when $p=\infty$, the dual of $L^1(dx)$ supplies the same bound for the essential supremum.
- [Rectangle uniqueness for measures on $\mathbb{R}^d$](../../../../MeasureTheory/measures/uniqueness-of-measures-on-euclidean-space/eq-of-forall-ioc-eq.md): the integrals against $\mu$ and $g\,dx$ agree on continuous compact tests. Increase nonnegative tents to indicators of bounded open intervals, then shrink right endpoints using local finiteness to get the same half-open interval masses. Apply finite-measure uniqueness after restriction to $(-N,N]$ (intersections of half-open intervals are half-open intervals or empty), then let $N$ increase.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=141), AMS Graduate Studies in Mathematics 157 (2014), §3.4, the density and its norm estimate are posed as an exercise in Problem 3.35, p. 129. The Herglotz representation and its imaginary part are (3.94)–(3.96), p. 121. The hint invokes interval inversion and Hölder; the test-function and duality argument above is an independent proof.
