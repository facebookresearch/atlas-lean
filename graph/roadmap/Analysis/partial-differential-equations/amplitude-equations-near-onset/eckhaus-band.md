# Eckhaus band for stationary waves

Fix $\varepsilon>0$ and $k\in\mathbb R$ with $k^2<\varepsilon$. In
$\partial_t A=\varepsilon A+\partial_x^2 A-|A|^2 A$ on the line, linearise
about the stationary wave $A_k=\sqrt{\varepsilon-k^2}\,e^{ikx}$.
Here $A$ is complex, $x$ is position, $t$ is time and $i^2=-1$.

For real $q\ne0$, use paired sidebands

$$
\delta A(x,t)=e^{ikx}\bigl(u(t)e^{iqx}+\overline{v(t)}e^{-iqx}\bigr),
$$

where the bar denotes complex conjugation. A rate $\lambda\in\mathbb C$
means that $(u(t),v(t))=e^{\lambda t}(u_0,v_0)$ for a nonzero vector
$(u_0,v_0)\in\mathbb C^2$ solves the coefficient system obtained by keeping
only terms linear over $\mathbb R$ in $\delta A$. Let $s(q)$ be the largest
real part among its two eigenvalues.

Call the wave strictly stable at the diffusive scale if the maximal rate
has a strictly negative quadratic coefficient as $q$ tends to zero.
The Eckhaus criterion is

$$
\lim_{q\to0}\frac{s(q)}{q^2}<0
\quad\Longleftrightarrow\quad k^2<\frac{\varepsilon}{3}.
$$

For $\varepsilon/3<k^2<\varepsilon$ one has $s(q)>0$ for all sufficiently
small nonzero $q$. At $k^2=\varepsilon/3$ the displayed limit is zero.

## Depends on

- [Coordinate derivatives of real and imaginary parts](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Real square root](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Complex exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Eigenvector of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)

## Proof depends on

- [Stationary waves for real Ginzburg–Landau dynamics](stationary-waves.md)
- [Derivative of the complex exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Chain rule over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Product rule in a normed algebra](../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Differentiation through conjugation](../../calculus-in-normed-spaces/frechet-derivatives/differentiation-and-involution/the-derivative-after-applying-an-involution.md)
- [Modulus of an exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Eigenvalues as characteristic roots](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/has-eigenvalue-iff-is-root-charpoly.md)

## Sources

- M. C. Cross and P. C. Hohenberg, [*Pattern formation outside of equilibrium*](https://authors.library.caltech.edu/records/kpr6z-ndm09), *Reviews of Modern Physics* **65** (1993), 851–1112, §IV.A.1.a(ii), pp. 876–877, (4.13)–(4.24), with the transverse wave number set to zero; §IV.A.2.a, pp. 882–883, (4.70)–(4.71) and the discussion following (4.77). The strict test uses the longitudinal diffusion coefficient, not merely the sign at each fixed nonzero wave number.
