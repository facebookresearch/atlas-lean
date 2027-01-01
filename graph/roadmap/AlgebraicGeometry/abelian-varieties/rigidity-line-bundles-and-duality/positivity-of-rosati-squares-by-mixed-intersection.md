# Positivity of Rosati squares by mixed intersection

Let $(A,\lambda)$ be a polarized abelian variety of dimension $g>0$ over any field $k$. Over an algebraic closure choose an ample line bundle $L$ inducing $\lambda$. For $f\in\operatorname{End}_k(A)$ let $f^\dagger=\lambda^{-1}f^\vee\lambda$ in the rational endomorphism algebra. Define the trace of the Rosati square $f^\dagger f$ by the coefficient of $T^{2g-1}$ in the polynomial with values

$$
\frac{\deg(T\lambda+f^\vee\lambda f)}{\deg\lambda}\qquad(T=1,2,\ldots).
$$

Here the degree of a non-isogeny is zero. This polynomial exists, and the trace is

$$
\operatorname{Tr}(f^\dagger f)=\frac{2g}{(L^g)}Q(f),\qquad Q(f)=(L^{g-1}\cdot f^*L).
$$

The mixed intersection $Q$ is integer valued, is zero at zero and is strictly positive at every nonzero $f$. It satisfies

$$
Q(f+h)+Q(f-h)=2Q(f)+2Q(h),\qquad Q(nf)=n^2Q(f)\quad(n\in\mathbb Z).
$$

In particular the trace is positive for every nonzero integral endomorphism. The coefficient convention uses a plus sign in the polynomial.

## Depends on

- [Polarization](polarization.md)
- [Dual abelian variety](dual-abelian-variety.md), for $f^\vee$
- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties
- The endomorphisms $\operatorname{End}_k(A)$ are group scheme homomorphisms $A\to A$ over $k$, added by the group law and multiplied by composition.
- Rational homomorphisms are obtained by tensoring homomorphism groups with $\mathbb Q$. Isogenies become invertible there.
- Intersection numbers are taken on the geometric variety, with line bundles represented by their divisor classes. The power notation in an intersection denotes repeated factors.

## Proof depends on

- [Degree of the homomorphism associated to a line bundle](degree-of-the-homomorphism-associated-to-a-line-bundle.md).
- [Riemann–Roch for a line bundle on an abelian variety](riemann-roch-for-a-line-bundle.md).
- The assignment $M\mapsto\varphi_M$ sends tensor product to addition and satisfies $\varphi_{f^*M}=f^\vee\varphi_M f$. Dualization is additive on homomorphisms. Degrees are invariant under field extension.
- Intersection numbers are symmetric multilinear in the line bundle classes. An ample bundle has a very ample positive power, and a nonzero effective divisor has positive degree for a very ample bundle.
- A nonzero group homomorphism from an abelian variety has positive-dimensional geometric image. A hyperplane through one image point but missing another pulls back to a nonzero effective Cartier divisor.
- Two rational polynomials agreeing at every positive integer coincide.

## Expansion

Check the trace normalization against the sources. Expand the square of the Euler characteristic for $L^{\otimes T}\otimes f^*L$. To prove the parallelogram identity, compare the homomorphisms associated to the two tensor products before comparing their mixed intersections.

## Sources

- D. Mumford, *Abelian Varieties*, 1970, and J. S. Milne, *Abelian varieties*, in *Arithmetic Geometry*, 1986, for the polarized setting. The coefficient calculation uses the degree formula and Riemann–Roch.
