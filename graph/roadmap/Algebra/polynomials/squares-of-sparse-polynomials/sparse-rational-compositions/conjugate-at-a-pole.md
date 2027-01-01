# A conjugate controlling all integer exponents at a pole

Let $k$ be algebraically closed of characteristic zero. Suppose $h(x)=p(x)/x^e$, where $p\in k[x]$, $p(0)\ne0$ and $e$ is an integer with $0<e<d=\deg p$. Assume $h$ satisfies (H1) or (H2) and is not $ax^r+b+cx^{-r}$ for any $a,b,c\in k$ and integer $r\ge1$.

There is a conjugate $y$ of $x$ over $k(h(x))$ in an algebraic closure of $k(x)$, distinct from $x$ and, in (H2), from $\eta/x$ for the parameter $\eta$ of that decomposition. With $K=k(x,y)$ one has $[K:k(x)]=[K:k(y)]=\delta\le d-1$. For this **one** choice of $y$:

- For every $u\in k(t)$, $u(x)=u(y)$ implies $u(x)\in k(h(x))$.
- For every $m,n\in\mathbb Z$,

    $$
    \deg_K(x^m y^n)\ge \frac{\delta}{63}\max\{|m|,|n|\}.
    $$

Here $\deg_K z=[K:k(z)]$ for $z\notin k$, and $\deg_K z=0$ for a nonzero constant.

## Depends on

- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [The two inner-factor conditions for Laurent polynomials](laurent-inner-normal-forms.md)
- [Laurent polynomials](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tropical-varieties/laurent-poly.md)
- [Algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- [Generated subfields](../../../../FieldTheory/extensions-and-closure/generated-subfield.md)
- [Finite extensions of a rational function field](../../../../NumberTheory/function-fields/algebraic-function-fields-in-one-variable/finite-extensions-of-a-rational-function-field.md)
- [Degree of a reduced rational function](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/extension-degree.md)

## Proof depends on

- [Rational functions agreeing at two points of a Laurent fibre](equalizer-for-a-laurent-inner-function.md), for the fixed-subfield assertion with any conjugate satisfying the exclusions above.
- [Irreducibility of the reduced relation polynomial](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/irreducible-relation.md)
- [Lüroth’s theorem](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/luroth-theorem.md)
- [Tower law for extension degrees](../../../../LinearAlgebra/bases-and-dimension/tower-law.md)
- [Order at a place](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/place/ord.md)
- [Degree of the pole divisor of a separating element](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/degrees-of-divisors-over-k-y-with-ramification-o/degree-eq-finrank-adjoin-of-eq-max-neg-o.md)
- [Fundamental identity for places over a given place](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/sum-ramification-index-mul-inertia-deg.md)
- [Puiseux’s theorem](../../../../FieldTheory/extensions-and-closure/algebraic-closures/puiseux-s-theorem/puiseux-theorem.md)
- [Müller’s alternatives for a Laurent polynomial with two poles](two-pole-monodromy.md), for (H1) with comparable pole orders.

## Expansion

Choose a single conjugate for the height bound, avoiding the excluded values. For pole orders $e$ and $s=d-e$, distinguish $\delta\le63$, the range $\min(e,s)\le\tfrac34\max(e,s)$ of Lemma 3.1, and the remaining large-degree case. In the last case record the branch counts in the selected factor for (H1) and the quadratic lifts over $x+\eta/x$ for (H2).

Check the three ranges and the constant $63$ against the cited argument.

## Sources

- Clemens Fuchs and Umberto Zannier, [*Composite rational functions expressible with few terms*](https://ems.press/content/serial-article-files/31810), *J. Eur. Math. Soc.* **14** (2012), no. 1, 175–208, §2, pp. 182–184, §3, pp. 186–192 (Lemma 3.1 and the degree comparison), and §5.2, equation (8) and its proof, pp. 199–203.
