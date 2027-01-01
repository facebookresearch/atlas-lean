# Best polynomial approximation to a resolvent on a real interval

Fix $a>1$ and an integer $m\ge0$. Put $d=(a+\sqrt{a^2-1})^{-1}$ and $E_m=d^m/(a^2-1)$. For the first-kind Chebyshev polynomials $T_j$, given by $T_j(\cos\theta)=\cos(j\theta)$ for every integer $j$ (so $T_{-1}=T_1$, which is used when $m=0$), set

$$
 W_m(x)=T_{m+1}(x)-2dT_m(x)+d^2T_{m-1}(x),\qquad
 P_m(x)=\frac{1-E_m W_m(x)/(2d)}{a-x}.
$$

After cancellation $P_m$ is a real polynomial of degree at most $m$. Among all complex polynomials $P$ of degree at most $m$ it uniquely minimizes the uniform error $\max_{x\in[-1,1]}|(a-x)^{-1}-P(x)|$ for $x\mapsto (a-x)^{-1}$ on $[-1,1]$, and its error is exactly $E_m$.

The same polynomial uniquely minimizes the **worst-case** operator-norm error $\sup_A\|(aI-A)^{-1}-P(A)\|$, where $A$ ranges over all bounded self-adjoint contractions ($A=A^*$ and $\|A\|\le1$) on nonzero complex Hilbert spaces and the norm is the operator norm induced by the Hilbert-space norm. This error is also $E_m$; the claim is not that every individual operator has this error. In the resolvent convention $R_A(z)=(A-zI)^{-1}$, the inverse $(aI-A)^{-1}$ is $-R_A(a)$.

## Depends on

- [Monic Chebyshev polynomial](../minimax-property-of-the-chebyshev-polynomials/chebyshev-monic.md)
- [Cosine of a multiple angle via Chebyshev polynomials](../../../Algebra/orthogonal-polynomials/cosine-of-a-multiple-angle-via-chebyshev-polynom/statement.md): the first-kind Chebyshev polynomials $T_j$ for every integer $j$, with $T_j(\cos\theta)=\cos(j\theta)$ and $T_{-1}=T_1$.
- [Equioscillation of a polynomial approximation](equioscillates.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)

## Proof depends on

- [Chebyshev equioscillation theorem (sufficiency)](not-lt-of-equioscillates.md)
- [Blaschke factors](../../complex-analysis/analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-factor.md)
- [Uniqueness of the equioscillating best approximation](eq-of-equioscillates.md)
- [The Chebyshev–Blaschke approximant to 1/(a − x) equioscillates on [−1, 1]](the-chebyshev-blaschke-approximant-to-a-reciprocal-equioscillates.md): $P_m$ is a real polynomial of degree at most $m$ and equioscillates against $1/(a-x)$ with amplitude $E_m$ at $m+2$ points.
- [A polynomial over an integral domain has at most as many roots as its degree](../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md): the imaginary part of a competing polynomial whose error is at most $E_m$ vanishes at the $m+2$ alternation points, so it is zero.
- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): the continuous error $|(a-x)^{-1}-P(x)|$ attains its maximum on $[-1,1]$.
- [Spectral radius formula in a complex Banach algebra](../../operator-algebras/banach-algebras-and-functional-calculus/spectral-radius-formula.md): $r(A)=\lim\|A^n\|^{1/n}\le\|A\|\le1$, so $\sigma(A)$ lies in the closed unit disc and $a\notin\sigma(A)$.
- [The C\*-algebra of bounded operators on a Hilbert space](../../operator-algebras/representations-and-states/gns-construction/bounded-operators-hilbert-cstar-algebra.md): for a nonzero complex Hilbert space $H$, the bounded operators with the operator norm, composition, the identity and the adjoint form a unital C*-algebra.
- [C*-algebra, not necessarily with an identity element](../../operator-algebras/cstar-foundations/cstar-algebra.md): the definition used for that algebra.
- [Adjoint of a composition of bounded operators](../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/adjoint-comp.md): $(ST)^*=T^*S^*$, so $((aI-A)^{-1})^*=(aI-A)^{-1}$ and a real polynomial in $A$ is self-adjoint.
- [A self-adjoint element of a unital C*-algebra has real spectrum](../../operator-algebras/banach-algebras-and-functional-calculus/spectra-of-elements-in-c-algebras/cstar-hermitian-real-spectrum.md): $\sigma(A)\subseteq\mathbb R$, hence $\sigma(A)\subseteq[-1,1]$.
- [Spectral inclusion for a polynomial times an inverse linear factor in a Banach algebra](../../operator-algebras/banach-algebras-and-functional-calculus/spectral-inclusion-for-a-polynomial-times-an-inverse-linear-factor.md): $\sigma\bigl((aI-A)^{-1}-P_m(A)\bigr)\subseteq\{(a-\lambda)^{-1}-P_m(\lambda):\lambda\in\sigma(A)\}\subseteq[-E_m,E_m]$.
- [The norm of a self-adjoint element of a unital C*-algebra equals its spectral radius](../../operator-algebras/banach-algebras-and-functional-calculus/spectra-of-elements-in-c-algebras/cstar-hermitian-norm-spectral-radius.md): the self-adjoint operator $(aI-A)^{-1}-P_m(A)$ has norm equal to its spectral radius.

## Related topics

- [Normalized Chebyshev bound on a positive interval](../minimax-property-of-the-chebyshev-polynomials/normalized-chebyshev-bound-on-a-positive-interval.md): bounds a normalized residual polynomial on a positive interval rather than the uniform error for its reciprocal.

## Expansion

- Check the resolvent convention against [Gerald Teschl, *Mathematical Methods in Quantum Mechanics* (§2.4, (2.71), p. 83)][teschl2014mathematical].
- Check the extremal polynomial, its alternation and its least error against N. I. Achieser, *Theory of Approximation*, Chapter II, §37, pp. 58–60.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=96), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §2.4, (2.71), printed p. 83, for the resolvent convention $R_A(z)=(A-zI)^{-1}$.

- N. I. Achieser, *Theory of Approximation*, translated by C. J. Hyman, Ungar (1956), Chapter II, §37, pp. 58–60: Chebyshev’s extremal polynomial of degree at most $m$ for the reciprocal on the real interval, its alternation and its least error. The polynomial on this page is the same best real approximant by uniqueness under equioscillation.

The extension to polynomials with complex coefficients and the worst-case operator-norm conclusions are derived here.

[teschl2014mathematical]: https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=96
