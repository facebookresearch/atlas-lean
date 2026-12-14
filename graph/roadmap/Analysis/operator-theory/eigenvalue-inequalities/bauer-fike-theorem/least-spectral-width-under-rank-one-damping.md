# Least spectral width under rank-one damping

Let $H$ be Hermitian on $\mathbb C^n$, $n\ge2$. Damp a single unit direction $v$ with strength $\gamma>0$, so the perturbed matrix is $K=H-i\gamma vv^*$. Write its eigenvalues, with algebraic multiplicities, as $x_j-i y_j$. Prescribe positive numbers $d_1,\ldots,d_n$ and require a labeling for which $y_j\ge d_j$ for every $j$. The floors bound $-\operatorname{Im}z_j=y_j$. In the convention $z_j=E_j-i\Gamma_j/2$ they read $\Gamma_j\ge 2d_j$. They are not uniform exponential bounds on the norm of an evolution. Both $H$ and the damping channel and strength may vary.

The least possible width $W=\lambda_{\max}(H)-\lambda_{\min}(H)$ is the unique $W_*>0$ solving

$$\sum_{j=1}^n 2\arctan\frac{W_*}{2d_j}=(n-1)\pi.$$

Equality holds exactly when the damped eigenvalues are $m-i d_j$ for a common real $m$, the midpoint of the undamped band. For each $m$ there is exactly one such realization up to a simultaneous unitary change of basis (the phase of $v$ does not affect the channel); its strength is $\sum_j d_j$. Reconstruction below applies even to repeated damped eigenvalues. If all floors equal $d$, the least width is $2d\cot(\pi/(2n))$ and at equality the damped matrix has a single Jordan block of size $n$.

For fixed floors, if $W=W_*+\varepsilon$ and $m$ is the actual midpoint, then for sufficiently small $\varepsilon\ge0$ every admissible labeling satisfies

$$0\le y_j-d_j\le C\varepsilon,\qquad |x_j-m|\le C\sqrt\varepsilon.$$

The constants can depend on the floors and dimension. Both orders are sharp, even with those quantities fixed.

## Depends on

- [Scalar spectral measure of a vector](../../spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/exists-spectral-measure.md): the spectral law of the unit vector in $H$ gives weights $w_e=\|E_H(\{e\})v\|^2$ at the distinct undamped eigenvalues $e$. They sum to one. In an orthonormal eigenbasis, $vv^*$ is the orthogonal projection onto the line of $v$.

## Proof depends on

- [Multiplicative matrix determinant lemma for invertible matrices](../../../../LinearAlgebra/determinants-and-matrix-identities/matrix-determinant-lemma/det-add-vec-mul-vec-of-is-unit-det.md): let $p(z)=\det(zI-H)$ and $P(z)=\det(zI-K)$. Off the real spectrum of $H$ the rank-one determinant identity gives

$$P(z)=p(z)\left(1+i\gamma\sum_e\frac{w_e}{z-e}\right).$$

Consequently $P=p+iq$ with $p,q$ real-coefficient polynomials, $q$ of degree $n-1$ and leading coefficient $\gamma$. These assertions follow as polynomial identities; the real and imaginary parts here are taken **coefficientwise**. In particular, if the damped eigenvalues are all strictly below the real axis, their list fixes $P(z)=\prod_j(z-x_j+i y_j)$ and fixes $\gamma=\sum_j y_j$ by its coefficient of degree $n-1$.

**Reconstruction from the lower half-plane roots.** Conversely, prescribe any such multiset with all $y_j>0$. For real $u$, choose the continuous argument

$$\Phi(u)=\sum_j\arg(u-x_j+i y_j),\qquad 0<\arg(u-x_j+i y_j)<\pi.$$

It decreases from $n\pi$ to zero, with derivative $-\sum_j y_j/((u-x_j)^2+y_j^2)<0$. Since $p(u)=|P(u)|\cos\Phi(u)$, the $n$ real points $e$ at half-odd-integer multiples of $\pi$ are exactly its simple roots. At each such $e$,

$$\frac{q(e)}{p'(e)}=-\frac1{\Phi'(e)}>0.$$

The partial fractions of $q/p$ therefore have positive residues, summing to $\gamma$ by its leading term. Give $H$ the diagonal entries $e$ in increasing order, and $v$ the positive entries $\sqrt{q(e)/(\gamma p'(e))}$. This is a unit vector, and the determinant identity proves that the resulting characteristic polynomial is precisely $P$. Conversely the identity forces these eigenvalues of $H$ and these squared coordinates. Their phases can be removed by a diagonal unitary, so this is the complete classification. The nonzero coordinates and distinct $e$ make $v$ cyclic for $H$ by Vandermonde interpolation. Repeated roots of $P$ cause no difficulty: for a damped eigenvalue $z$ the eigenvector equation forces any eigenvector into the line spanned by $(zI-H)^{-1}v$, since $z$ is not real. Hence each distinct damped root has one Jordan block of its algebraic multiplicity.

**Width and equality.** Write $L,U$ for the smallest and largest roots of $p$. From their argument levels, $\Phi(L)-\Phi(U)=(n-1)\pi$. With $h=(U-L)/2$, $m=(U+L)/2$, $r_j=x_j-m$, integration of $-\Phi'$ gives

$$ (n-1)\pi=\sum_j I_h(r_j,y_j),\qquad I_h(r,y)=\arctan((h-r)/y)+\arctan((h+r)/y).$$

This is the angle contributed by one damped eigenvalue across the full undamped band. As a function of $r$ it is even, with derivative for $r>0$ equal to

$$-\frac{4hry}{(y^2+(h+r)^2)(y^2+(h-r)^2)}.$$

Thus it is strictly maximized when the damped real part is centered. Its centered maximum $2\arctan(h/y)$ strictly decreases with $y$. Substituting the floors gives the claimed lower bound: the sum of centered maxima at width $W$ increases strictly from zero to $n\pi$, crossing $(n-1)\pi$ exactly once. Equality forces every $r_j=0$ and $y_j=d_j$. To see attainability, reconstruct from the roots $m-i d_j$. Reflection about $m$ sends $\Phi$ to $n\pi-\Phi$, so the two extreme roots of $p$ have midpoint $m$. All the inequalities are then equalities. For equal floors the scalar equation gives the stated cotangent formula and the single repeated root has geometric multiplicity one by reconstruction.

**Stability from the excess width.** Put $S(W)=\sum_j 2\arctan(W/(2d_j))$. For $0\le\varepsilon\le1$, $0\le S(W)-S(W_*)\le C_0\varepsilon$ by bounded derivatives on $[W_*,W_*+1]$. This difference is the sum, for each $j$, of two nonnegative deficits: $I_h(0,d_j)-I_h(0,y_j)$ and $I_h(0,y_j)-I_h(r_j,y_j)$. In particular each is at most $C_0\varepsilon$. For small enough $\varepsilon$ the first forces $y_j<d_j+1$: the difference between the centered values at $d_j$ and $d_j+1$ has strictly positive minimum on the compact allowed interval for $h$. On $d_j\le y\le d_j+1$, the derivative in $y$ of $2\arctan(h/y)$ equals $-2h/(h^2+y^2)$, uniformly bounded away from zero in absolute value. This proves the linear estimate.

The real part of any eigenvalue of $K$ lies in $[L,U]$: evaluate the real part of the quadratic form in its normalized eigenvector. Thus $|r_j|\le h$. In the displayed derivative of $I_h(r,y)$, the factor multiplying $-r$ has a positive lower bound on $0\le r\le h$, $W_*/2\le h\le (W_*+1)/2$, $d_j\le y\le d_j+1$. Integrating gives a lower bound $c r_j^2$ for the second deficit, proving the square-root estimate.

For linear sharpness, replace the centered damped roots of an optimizer by $-i(1+t)d_j$, with $t>0$ and midpoint zero. By scaling the argument equation, $W=(1+t)W_*$ while every width excess equals $t d_j$. For square-root sharpness keep the widths fixed at their floors; move the real part of the first root to $t$, that of the second to $-t$, and keep all others at zero. Reconstruct for each real $t$ near zero. Write $p_t(u)$ for the coefficientwise real part of the prescribed monic polynomial. At $t=0$ its $n$ real roots are simple. Apply the [Implicit function theorem](../../../real-functions/multivariable-calculus/implicit-function-theorem.md) with $k=2$ to $p_t(u)=0$ in disjoint neighborhoods of these roots. For small $t$ the branches stay in the same order and exhaust the $n$ roots, so in particular the extreme roots and their difference $W(t)$ are twice continuously differentiable. Replacing $t$ by $-t$ reflects all real parts, and reflects the undamped spectrum as well by the argument levels. Hence $W(t)$ is even and $W(t)-W_*=O(t^2)$. Equality is impossible for $t\ne0$, and at least one of the displaced real parts is $|t|$ or more from the new midpoint. No estimate with exponent greater than $1/2$ can hold. Neither construction requires distinct floors.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=62), AMS Graduate Studies in Mathematics 157 (2014), (1.29), printed p. 50, for orthogonal projections, and (2.16)–(2.18), printed p. 67, for the quadratic form, polarization and Hermitian conventions. The rank-one damping model is a hypothesis; the width optimization, reconstruction, rigidity and examples are deductions here.
