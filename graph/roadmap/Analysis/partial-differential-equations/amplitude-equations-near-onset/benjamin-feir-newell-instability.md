# Benjamin–Feir–Newell instability of the plane-wave family

Let $\varepsilon>0$ and $c_1,c_3\in\mathbb R$. For complex $A$ on the line
use the convention $i^2=-1$ and

$$
\partial_t A=\varepsilon A+(1+ic_1)\partial_x^2 A-(1-ic_3)|A|^2 A.
$$

For each real $k$ with $k^2<\varepsilon$, set

$$
\theta=kx-\Omega_k t,\qquad \Omega_k=-c_3\varepsilon+(c_1+c_3)k^2,
\qquad A_k(x,t)=\sqrt{\varepsilon-k^2}\,e^{i\theta},
$$

where $x$ is position and $t$ is time. Linearise at $A_k$ over $\mathbb R$
and take perturbations

$$
\delta A(x,t)=e^{i\theta}\bigl(u(t)e^{iqx}+\overline{v(t)}e^{-iqx}\bigr),
$$

with real modulation wave number $q$ and the bar denoting complex conjugation.

If $1-c_1c_3<0$, **every** such plane wave, including the spatially uniform
$A_0$, is linearly unstable to sidebands. For each $k$ in the stated band
there is a $q\ne0$ for which the system for $(u,v)$ has an eigenvalue
$\lambda\in\mathbb C$ with $\operatorname{Re}\lambda>0$. In other words,
the linearised equation admits the perturbation above with
$(u(t),v(t))=e^{\lambda t}(u_0,v_0)$ for some nonzero $(u_0,v_0)\in\mathbb C^2$.

## Depends on

- [Coordinate derivatives of real and imaginary parts](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Real square root](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Complex exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Eigenvector of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)

## Proof depends on

- [Plane-wave frequency for complex Ginzburg–Landau dynamics](plane-wave-frequency.md)
- [Derivative of the complex exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Chain rule over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Product rule in a normed algebra](../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Differentiation through conjugation](../../calculus-in-normed-spaces/frechet-derivatives/differentiation-and-involution/the-derivative-after-applying-an-involution.md)
- [Modulus of an exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Eigenvalues as characteristic roots](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/has-eigenvalue-iff-is-root-charpoly.md)
- [Implicit function theorem](../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- [Taylor expansion with Lagrange remainder](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)

## Remarks

The source's claims beyond the statement above. Cross and Hohenberg
(p. 881, (4.57b) and the following paragraph) describe a stable band
and distinguish loss of stability at long wavelengths from onset at a
finite modulation wave number. The statement above does not cover a
family-wide equivalence for all sufficiently small nonzero sidebands
or decide the case $c_1c_3=1$.

## Sources

- M. C. Cross and P. C. Hohenberg, [*Pattern formation outside of equilibrium*](https://authors.library.caltech.edu/records/kpr6z-ndm09), *Reviews of Modern Physics* **65** (1993), 851–1112, §IV.A.1.c, pp. 880–881, (4.49)–(4.53b) for the equation and carriers, (4.55)–(4.56) for the paired perturbation and (4.57a) for the sufficient condition. The lower sideband coefficient in (4.56) is written here as the conjugate of $v$.
