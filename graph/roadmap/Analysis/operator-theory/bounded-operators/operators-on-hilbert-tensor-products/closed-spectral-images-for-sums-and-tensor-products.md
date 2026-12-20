# When tensor sums and products need no closure of their spectral images

Let $A$ and $B$ be self-adjoint operators on separate nonzero separable complex Hilbert spaces. On finite sums of tensors $u\otimes v$ with $u\in D(A)$ and $v\in D(B)$, define $S(u\otimes v)=Au\otimes v+u\otimes Bv$. If at least one factor operator is bounded, then

$$\sigma(\overline S)=\{a+b:a\in\sigma(A),\ b\in\sigma(B)\}.$$

If both operators are bounded, their bounded tensor product satisfies

$$\sigma(A\otimes B)=\{ab:a\in\sigma(A),\ b\in\sigma(B)\}.$$

The bar on $S$ is the closure of its graph. There is no set closure on either right-hand side: every spectral value there is an actual sum or product of two spectral values, not merely a limit of such values.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md): the meaning of $\sigma(\cdot)$ for $\overline S$, $A$, $B$ and $A\otimes B$.
- [The adjoint of a partial linear map](../../spectral-theory/partial-hilbert-operators/adjoint-of-a-partial-linear-map.md): $A$ and $B$ are self-adjoint, that is, equal to their adjoints, domains included.
- [Tensor polynomial on the common power domain](../../spectral-theory/spectrum-of-self-adjoint-operators/polynomials-in-self-adjoint-tensor-factors/tensor-polynomial-on-the-common-power-domain.md): $S$ is the tensor polynomial for $P(x,y)=x+y$ on its degree-one domain.
- [Closedness of a partial linear map](../../spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md): the closure of the tensor sum is an operator on the completed Hilbert tensor product.
- [Pure operator tensor acts as the completed tensor map](../adjoints-projections-and-block-operators/operators-on-hilbert-tensor-products/map-lcompletion-linear-tmul.md): on pure tensors the bounded product acts as $Au\otimes Bv$, not as the composition of two maps on one space.
- [Bounded linear operator between normed spaces, and its operator norm](../operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): outside the spectrum the shifted operator from its domain onto the full Hilbert space has a bounded two-sided inverse.

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../spectral-theory/spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md): represent the factors by multiplication by real functions $a(x),b(y)$ in finite measure spaces. The spectrum of a maximal real multiplier $m$ is its essential range: when $|m-z|\ge\delta>0$ almost everywhere, multiplication by $(m-z)^{-1}$ gives a bounded inverse into the maximal domain. Otherwise, normalized indicators of $\{|m-z|<1/n\}$ give unit domain vectors with residual at most $1/n$. This also shows that bounded factors have closed bounded real spectra.
- [Completed Tensor Product](../../../hilbert-spaces/hilbert-tensor-products/completed-tensor-product.md): on the product measure space a pure tensor corresponds to the product of its functions: product integration preserves the inner product. Products of the two countable orthonormal bases are complete there: if a square-integrable function is orthogonal to every product, its coefficients against each basis vector in the second variable vanish as functions of the first variable, by Fubini and completeness of the first basis. Outside a single null set every such coefficient vanishes, hence so does the function by completeness of the second basis. In this representation use $m=a+b$ or $m=ab$. For the sum, cutting off to $\{|a|,|b|\le N\}$ approximates any vector of the maximal multiplier domain in graph norm by dominated convergence applied to the vector and its image. On that rectangle $m$ is bounded, and the same product-basis argument on the restricted factor spaces approximates each cutoff by finite sums of products supported there. Their factors belong to the individual domains, so this maximal multiplier is exactly $\overline S$. For the bounded product the identification follows directly by continuity.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): write $P(s,t)=s+t$ or $st$. Each multiplier belongs to its own essential range almost everywhere (cover the complement by countably many open intervals of null preimage). Conversely, for any two values in the essential ranges and any neighborhood of their image under $P$, continuity supplies factor neighborhoods whose product maps into it. The preimage rectangle has positive product measure. Hence the essential range of $P(a,b)$ is exactly the closure of the indicated set of sums or products.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): for sums with one bounded factor, say $A$, from any converging sequence $a_n+b_n\to s$ extract a subsequence with $a_n\to a\in\sigma(A)$ by compactness. Along it $b_n\to s-a\in\sigma(B)$ by closedness, so $s$ is a sum. For products both spectra are compact, so from any converging sequence of products extract a subsequence along which both factors converge in their spectra. The product of the limits realizes the given value, including zero; no division is needed.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=156), AMS Graduate Studies in Mathematics 157 (2014), §4.6. Removing the closures under the two stated boundedness assumptions is posed as an exercise in Problem 4.13, p. 144, following Theorem 4.17 and (4.50)–(4.55), pp. 143–144. The multiplier spectrum test is (2.75)–(2.77), p. 84.
