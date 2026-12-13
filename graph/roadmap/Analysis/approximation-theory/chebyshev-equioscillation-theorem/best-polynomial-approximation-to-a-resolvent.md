# Best polynomial approximation to a resolvent on a real interval

Fix $a>1$ and an integer $m\ge0$. Put $d=(a+\sqrt{a^2-1})^{-1}$ and $E_m=d^m/(a^2-1)$. For the first-kind Chebyshev polynomials $T_j$, with $T_{-1}=T_1$ when $m=0$, set

$$
 W_m(x)=T_{m+1}(x)-2dT_m(x)+d^2T_{m-1}(x),\qquad
 P_m(x)=\frac{1-E_m W_m(x)/(2d)}{a-x}.
$$

After cancellation $P_m$ is a real polynomial of degree at most $m$. Among all complex polynomials of degree at most $m$ it uniquely minimizes the uniform error for $x\mapsto (a-x)^{-1}$ on $[-1,1]$, and its error is exactly $E_m$.

The same polynomial uniquely minimizes the **worst-case** operator-norm error $\sup_A\|(aI-A)^{-1}-P(A)\|$, where $A$ ranges over all bounded self-adjoint contractions on nonzero complex Hilbert spaces. This error is also $E_m$; the claim is not that every individual operator has this error.

## Depends on

- [Monic Chebyshev polynomial](../minimax-property-of-the-chebyshev-polynomials/chebyshev-monic.md): use the unscaled polynomials $T_j(\cos\theta)=\cos(j\theta)$, not their monic multiples. They obey $T_0=1,T_1=x,T_{j+1}=2xT_j-T_{j-1}$ by the cosine addition law.
- [Equioscillation of a polynomial approximation](equioscillates.md): the norm in the scalar minimization is the supremum of the modulus of the approximation error. For a real candidate it suffices to exhibit $m+2$ distinct ordered points of alternating maximal error.
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/bounded-linear-operator.md): the operator norm is induced by the Hilbert-space norm. A self-adjoint contraction satisfies $A=A^*$ and $\|A\|\le1$, so its spectrum lies in $[-1,1]$. The inverse in the statement is well defined; with the convention $R_A(a)=(A-aI)^{-1}$ it equals $-R_A(a)$.

## Proof depends on

- [Chebyshev equioscillation theorem (sufficiency)](not-lt-of-equioscillates.md): first check pole cancellation. Since $a=(d+d^{-1})/2$ and $0<d<1$, the recurrence gives $T_j(a)=(d^j+d^{-j})/2$, including the negative index convention. Thus $W_m(a)=(1-d^2)^2/(2d^{m+1})$; also $a^2-1=(1-d^2)^2/(4d^2)$. Hence $E_m W_m(a)/(2d)=1$. The numerator of $P_m$ has degree at most $m+1$ and vanishes at $a$, proving divisibility and the degree bound. Its error is $E_m W_m(x)/(2d(a-x))$. We next give the alternating points that certify its optimality.
- [Blaschke factors](../../complex-analysis/analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-factor.md): write $x=\cos\theta$, $z=e^{i\theta}$ and $B_d(z)=(z-d)/(1-dz)$, the negative of the factor normalized to be positive at zero. On the unit circle $|B_d|=1$ and $2d(a-x)=|1-dz|^2$. Multiplication by the conjugate denominator gives $W_m(x)/(2d(a-x))=\operatorname{Re}(z^m B_d(z))$, since the real part of $z^{m-1}(z-d)^2$ is $W_m(x)$. This gives the uniform error bound. For $0\le\theta\le\pi$, a continuous argument of $B_d(e^{i\theta})$ is twice the argument of $(1-d)\cos(\theta/2)+i(1+d)\sin(\theta/2)$, as follows by factoring out $e^{i\theta/2}$ from numerator and denominator. The latter argument increases strictly from zero to $\pi/2$ (its tangent is $[(1+d)/(1-d)]\tan(\theta/2)$ on the open interval). Thus the phase of $z^m B_d(z)$ increases strictly from zero to $(m+1)\pi$. At each of the $m+2$ integer multiples of $\pi$ its real part is alternately $+1$ and $-1$. Reversing the ordered angles gives ordered $x$ values with the same alternation up to the initial sign. The exact error, not just its upper bound, is $E_m$.
- [Uniqueness of the equioscillating best approximation](eq-of-equioscillates.md): equioscillation gives minimality and uniqueness among real polynomials. If a complex polynomial $Q$ had error at most $E_m$, the real polynomial obtained by taking the real part of each coefficient would have error at most $E_m$ on the real interval, so must equal $P_m$. At each alternation point the real part of the error already has modulus $E_m$, forcing its imaginary part to be zero. The polynomial formed from the imaginary parts of the coefficients has degree at most $m$ but at least $m+2$ distinct roots, hence vanishes. This also covers $m=0$.
- [Spectral integration against a projection-valued measure](../../operator-theory/spectral-theory/spectral-integration-against-a-pvm.md): for any competitor $P$ put $h(x)=(a-x)^{-1}-P(x)$. By spectral calculus the error operator is $h(A)$: multiplication of $(a-x)^{-1}$ by $a-x$ gives one on the spectrum. For any unit vector $v$ the squared error on $v$ is $\int|h|^2\,d\mu_v$, with $\mu_v$ a probability measure supported on $[-1,1]$, hence is at most $\max_{[-1,1]}|h|^2$. Conversely the scalar contractions $A=xI$ realize each value $|h(x)|$. The worst-case objective is therefore exactly the scalar uniform error for every $P$, so the preceding uniqueness and value apply unchanged.

## Related topics

- [Normalized Chebyshev bound on a positive interval](../minimax-property-of-the-chebyshev-polynomials/normalized-chebyshev-bound-on-a-positive-interval.md): bounds a normalized residual polynomial on a positive interval rather than the uniform error for its reciprocal.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=96), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §2.4, (2.71), printed p. 83, and the multiplication-operator example (2.74)–(2.75), printed pp. 83–84, for the resolvent convention and the reciprocal multiplier. The explicit minimax polynomial, alternating phase certificate, uniqueness for complex coefficients and optimal error uniform over self-adjoint contractions are deductions here.
