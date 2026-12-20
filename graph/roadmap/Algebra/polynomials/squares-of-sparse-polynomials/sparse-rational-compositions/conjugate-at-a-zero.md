# A conjugate controlling nonnegative exponents at a zero

Let $k$ be algebraically closed of characteristic zero. Suppose $h(x)=x^e p(x)$ with $e\ge1$ an integer and $p\in k[x]$ nonconstant with $p(0)\ne0$. Assume $h$ satisfies (H1) or (H2). Write $d=\deg h$.

There is a conjugate $y\ne x$ of $x$ over $k(h(x))$ in an algebraic closure of $k(x)$ such that, for $K=k(x,y)$ and $\delta=[K:k(x)]=[K:k(y)]\le d-1$, both assertions hold:

- For every $u\in k(t)$, $u(x)=u(y)$ implies $u(x)\in k(h(x))$.
- For every pair of **nonnegative** integers $m,n$,

    $$
    \deg_K(x^m y^n)\ge \delta\max\{m,n\}.
    $$

Here $\deg_K z=[K:k(z)]$ for $z\notin k$, and $\deg_K z=0$ for a nonzero constant.

## Depends on

- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [The two inner-factor conditions for Laurent polynomials](laurent-inner-normal-forms.md)
- [Polynomials in one variable](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- [Generated subfields](../../../../FieldTheory/extensions-and-closure/generated-subfield.md)
- [Finite extensions of a rational function field](../../../../NumberTheory/function-fields/algebraic-function-fields-in-one-variable/finite-extensions-of-a-rational-function-field.md)
- [Degree of a reduced rational function](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/extension-degree.md)

## Proof depends on

- [Irreducibility of the reduced relation polynomial](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/irreducible-relation.md)
- [Lüroth’s theorem](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/luroth-theorem.md)
- [Tower law for extension degrees](../../../../LinearAlgebra/bases-and-dimension/tower-law.md)
- [Order at a place](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/place/ord.md)
- [Degree of the pole divisor of a separating element](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/degrees-of-divisors-over-k-y-with-ramification-o/degree-eq-finrank-adjoin-of-eq-max-neg-o.md)

## Sources

- Clemens Fuchs and Umberto Zannier, [*Composite rational functions expressible with few terms*](https://ems.press/content/serial-article-files/31810), *J. Eur. Math. Soc.* **14** (2012), no. 1, 175–208, §2, p. 182, §3, pp. 187–188 and Lemma 3.2 with the following degree comparison, pp. 191–192, and §5.3, p. 204.
