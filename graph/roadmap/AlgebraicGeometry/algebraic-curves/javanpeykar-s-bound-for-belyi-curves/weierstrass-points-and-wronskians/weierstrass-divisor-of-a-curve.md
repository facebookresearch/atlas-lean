# The Weierstrass divisor of a curve in characteristic zero

Let $k$ be an algebraically closed field of characteristic zero, and let $Y$ be a smooth projective connected curve over $k$ of genus $g\ge1$, with function field $k(Y)$. Let $\omega_1,\ldots,\omega_g$ be a basis of $H^0(Y,\Omega^1_Y)$ and put $n=g(g+1)/2$. For $t\in k(Y)\setminus k$ write $\omega_j=f_j\,dt$ with $f_j\in k(Y)$, let $D=d/dt$ be the derivation of $k(Y)$ over $k$ with $D(t)=1$, and define

$$
\mathrm{Wr}=\det\bigl(D^{i-1}f_j\bigr)_{1\le i,j\le g}\,(dt)^{\otimes n}.
$$

1. $\mathrm{Wr}$ is a nonzero rational section of $(\Omega^1_Y)^{\otimes n}$ that does not depend on $t$. Another basis of $H^0(Y,\Omega^1_Y)$ multiplies it by a nonzero constant.
2. For $P\in Y(k)$ the nonzero elements of $H^0(Y,\Omega^1_Y)$ have exactly $g$ different orders $a_1(P)<\cdots<a_g(P)$ of vanishing at $P$, and

    $$
    \operatorname{ord}_P(\mathrm{Wr})=\sum_{j=1}^g\bigl(a_j(P)-(j-1)\bigr)\ge0 .
    $$

3. The divisor of $\mathrm{Wr}$ is effective of degree $g^3-g$.

This divisor is the *Weierstrass divisor* of $Y$, and the points of its support are the *Weierstrass points* of $Y$. By item 2, $P$ is a Weierstrass point if and only if there is a nonzero regular differential on $Y$ that vanishes at $P$ to order at least $g$.

## Depends on

- [Genus of a smooth proper curve](../../jacobians-and-compactified-jacobians/jacobians-of-curves/genus.md)
- [Canonical differentials on a smooth projective curve](../arakelov-invariants/canonical-differentials-on-a-curve.md), for $\dim_kH^0(Y,\Omega^1_Y)=g$
- [Order of a differential at a place](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/complex-line-integrals-and-abel-jacobi-vectors/ord-differential.md)

## Proof depends on

- [Kähler differentials are unique multiples of dt for transcendental t](../../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/k-hler-differentials/exists-unique-smul-d-of-transcendental.md), for the rational differentials
- [A derivation extends uniquely to a finite extension in characteristic zero](../../../../FieldTheory/transcendental-extensions/differential-fields-and-logarithmic-derivatives/finite-extension.md), for the derivation $d/dt$ of $k(Y)$ over $k(t)$
- For a local parameter $t$ at $P\in Y(k)$, $dt$ generates $\Omega^1_Y$ at $P$: its class generates $\mathfrak m_P/\mathfrak m_P^2\cong\Omega^1_{Y,P}\otimes k$, and Nakayama's lemma applies
- [Canonical differentials on a smooth projective curve](../arakelov-invariants/canonical-differentials-on-a-curve.md), for the degree $2g-2$ of the divisor of every nonzero rational differential
- [Wronskian of a family of monomials](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-wronskians/wronskian-of-a-family-of-monomials.md), for the leading term of the determinant at a point

## Related results

- [Arakelov invariants of a curve over $\overline{\mathbb{Q}}$](../../arakelov-invariants-of-curves/arakelov-invariants-of-a-curve.md) has the same differential on a compact Riemann surface, with the constant factors $1/(l-1)!$ in the rows of the determinant.
- [A pointed Belyi map at the complex embeddings of a number field](../arakelov-invariants/belyi-map-at-complex-embeddings.md) compares the algebraic and the analytic divisor for a curve over a number field under the hypotheses stated there. No comparison for other fields is made on this page.

## Expansion

A good expansion has a page for the change of the variable $t$ in a Wronskian and one for item 2, with a basis whose orders at $P$ are $a_1(P),\ldots,a_g(P)$.

## Sources

- H. M. Farkas and I. Kra, *Riemann Surfaces*, 2nd edition, Graduate Texts in Mathematics 71, Springer, 1992, §III.5, for Weierstrass points and the Wronskian on a compact Riemann surface.

The algebraic form over $k$ and its proof are derived here.
