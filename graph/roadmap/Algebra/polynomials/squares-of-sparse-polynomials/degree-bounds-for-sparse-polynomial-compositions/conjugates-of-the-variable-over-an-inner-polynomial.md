# Conjugates of the variable over an indecomposable inner polynomial

Let $k$ be an algebraically closed field of characteristic zero and let $h\in k[x]$ have degree $d\ge2$. Suppose that $h$ is *indecomposable*: it is not $p(q(x))$ with $p,q\in k[t]$ of degree at least two. Let $y\ne x$ be an element of an algebraic closure of $k(x)$ with $h(y)=h(x)$, let $K=k(x,y)$ and $\delta=[K:k(x)]$.

1. $[K:k(y)]=\delta\le d-1$.
2. In $K$ the elements $x$ and $y$ have the same poles. There are exactly $\delta$ of them, and they are simple poles of $x$ and of $y$. The zeros of $x$, counted with their orders, have the total number $\delta$, and so have those of $y$.
3. The genus $\gamma$ of $K$ satisfies $\gamma\le\frac{(\delta-1)(\delta-2)}2$. If $S$ is the set of the places at which $x$ or $y$ has a zero or a pole, then $|S|\le3\delta$, and

    $$
    2\gamma-2+|S|\le\delta^2 .
    $$

4. Either $k(x)\cap k(y)=k(h(x))$, or $\delta=1$ and $y=\alpha x+\beta$ with $\alpha\in k^\times$ and $\beta\in k$.
5. If $u\in k[t]$ and $u(x)\in k(h(x))$, then $u=g\circ h$ for a polynomial $g\in k[t]$.

Items 1, 2, 3 and 5 hold without the hypothesis that $h$ is indecomposable.

## Depends on

- [Algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- [Generated subfields](../../../../FieldTheory/extensions-and-closure/generated-subfield.md)
- [Finite extensions of a rational function field](../../../../NumberTheory/function-fields/algebraic-function-fields-in-one-variable/finite-extensions-of-a-rational-function-field.md)
- [Genus of a finite separable extension of a rational function field](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/stichtenoth-genus-exists.md)
- [Order at a place](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/place/ord.md)

## Proof depends on

- [Irreducibility of the reduced relation polynomial](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/irreducible-relation.md) and [the extension degree given by a reduced rational function](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/extension-degree.md), for item 1
- [Tower law for extension degrees](../../../../LinearAlgebra/bases-and-dimension/tower-law.md)
- [Fundamental identity for places over a given place](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/sum-ramification-index-mul-inertia-deg.md), for the number of poles
- [Reverting a formal power series](../../../../RingTheory/formal-power-series/lagrange-inversion-theorem/reverting-a-formal-power-series/README.md) and the formal binomial series $(1+T)^{1/d}$ over $\mathbb Q$, whose $d$-th power is $1+T$ (`PowerSeries.binomialSeries_add` and `PowerSeries.binomialSeries_nat` in Mathlib), for the simple poles
- [Completeness forces closedness](../../../../Topology/uniform-spaces/complete-subsets-of-separated-uniform-spaces-are/completeness-forces-closedness.md), for the field of series in $1/x$ in the completion at a pole
- [Degree of the pole divisor of a separating element](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/degrees-of-divisors-over-k-y-with-ramification-o/degree-eq-finrank-adjoin-of-eq-max-neg-o.md) and [principal divisors in finite separable extensions of the rational function field](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/curve-function-fields-from-a-transcendental-elem/has-principal-divisors-of-finite-dimensi.md), for the number of zeros
- [Normal domain](../../../../RingTheory/integral-extensions/krull-cohen-seidenberg-theory/normal-domain.md): $k[x]$ is integrally closed in $k(x)$, for the coefficients of the minimal polynomial of $y$
- [Riemann's equality in large degree, from Riemann–Roch](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/lpolynomial/ell-eq-degree-add-one-sub-genus-ff-of-ri.md), for the bound on the genus
- [Lüroth's theorem](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/luroth-theorem.md), for item 4

## Expansion

Compare the statement with Lemma 3 of the cited article. The proof uses series in $1/x$ for the poles, polynomials in $x$ and $y$ of bounded total degree for the genus, and a polynomial generator of an intermediate field for item 4.

## Related topics

- [Genus and exceptional places for two generators of equal degree](../sparse-rational-compositions/genus-and-exceptional-places.md), a weaker bound without the condition on the poles

## Sources

- Umberto Zannier, *On the number of terms of a composite polynomial*, *Acta Arithmetica* **127** (2007), no. 2, 157–167, <https://doi.org/10.4064/aa127-2-5>, Lemma 3, pp. 160–161, for the degree, the genus and the poles of a conjugate, and §3, pp. 162–163, for the intersection of the two fields.
- The form given here and its proof are derived here.
